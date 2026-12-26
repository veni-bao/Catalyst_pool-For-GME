"""Exact finite checks for the two-edge GME inventory protocols. Python 3.10+."""
from collections import defaultdict
from fractions import Fraction as F
from math import comb
from itertools import product

HALF = F(1, 2)
ONE = F(1)
QUARTER = F(1, 4)


def protocol(M, policy, coarse):
    """X=AB, Y=BC. Each transition is (flag, new level, probability).
    All initial levels are visible to the parties. Random bits stay private.
    """
    assert M >= 1
    if policy == "geo":
        assert coarse
        pi = [HALF] + [F(2 ** (M-k), 2*(2**M-1)) for k in range(1, M+1)]
    elif policy == "fair":
        assert coarse
        pi = [F(1, 2**(k+1)) for k in range(M)] + [F(1, 2**M)]
    elif policy == "flat":
        pi = [F(1 if k in (0, M) else 2, 2*M) for k in range(M+1)]
    elif policy == "iid":
        pi = [F(comb(M,k), 2**M) for k in range(M+1)]
    else:
        raise ValueError(policy)
    rows = []
    for k in range(M+1):
        if policy == "geo":
            use = int(k > 0)
            store = F(2**(M-1), 2**M-1) if k == 0 else HALF * int(k < M)
        elif policy == "fair":
            use = int(k > 0)
            store = HALF if k < M-1 else int(k == M-1)
        elif policy == "flat":
            use = 0 if k == 0 else 1 if k == M else HALF
            store = 1 - use
        else:
            use = F(k, M)
            store = 1 - use
        # All policies act on exactly one independent input per round.
        raw = [("S", k-1, HALF*use), ("X", k, HALF*(1-use)),
               ("E", k+1, HALF*store), ("Y", k, HALF*(1-store))]
        rows.append([("F" if coarse and y != "S" else y, j, p)
                     for y,j,p in raw if p])
    target = {"S": QUARTER, "F": 1-QUARTER} if coarse else dict.fromkeys("SXEY",QUARTER)
    assert sum(pi) == 1
    marginal, rates = [F(0)]*(M+1), defaultdict(F)
    for k, row in enumerate(rows):
        assert sum(t[2] for t in row) == 1
        for y,j,p in row:
            assert 0 <= j <= M and p > 0
            marginal[j] += pi[k]*p
            rates[y] += pi[k]*p
    assert marginal == pi and rates == target
    return pi, rows, target


def one_step(proto, leak=False):
    """Compare to independent output times the *real* reference-pool joint law."""
    pi, rows, target = proto
    joint, ref = defaultdict(F), defaultdict(F)
    for k, row in enumerate(rows):
        for y,j,p in row:
            r = (k,j) if leak else j
            joint[y,r] += pi[k]*p
            ref[r] += pi[k]*p
    return HALF * sum(abs(joint[y,r]-t*p) for y,t in target.items() for r,p in ref.items())


def enumerate_history(proto, steps):
    """D_T for all flags AND the final pool, and separately for flags alone."""
    pi, rows, target = proto
    actual = {("",i): p for i,p in enumerate(pi)}
    ideal = {"": ONE}
    for _ in range(steps):
        nxt = defaultdict(F)
        for (word,k), pk in actual.items():
            for y,j,p in rows[k]:
                nxt[word+y,j] += pk*p
        actual = nxt
        ideal = {word+y: pw*p for word,pw in ideal.items() for y,p in target.items()}
    joint, flags = F(0), F(0)
    for word, pw in ideal.items():
        law = [actual.get((word,k), 0) for k in range(len(pi))]
        flags += abs(sum(law)-pw)
        joint += sum(abs(a-b*pw) for a,b in zip(law,pi))
    return HALF*joint, HALF*flags


def reverse_exit(M, T):
    """For flat full outputs: independent fair half steps killed at exit."""
    v = [0]*(2*M+1)
    for k in range(M+1):
        v[2*k] = 1 if k in (0,M) else 2
    for _ in range(2*T):
        v = [a+b for a,b in zip([0]+v[:-1], v[1:]+[0])]
    return 1-F(sum(v), 2*M*4**T)


def quantum_test(M):
    """Condition on the input always being X. Success removes a Y.
    p[j] is the probability of j successive successes, including p[0]=1.
    """
    pi, rows, _ = protocol(M, "geo", True)
    v = pi[:]
    prob = [sum(v)]
    for _ in range(M+1):
        nxt = [F(0)]*(M+1)
        for k, row in enumerate(rows):
            for label, j, p in row:
                if label == "S":
                    nxt[j] += 2*p*v[k]
        v = nxt
        prob.append(sum(v))
    d = one_step(protocol(M, "geo", True))
    assert prob[1] == HALF and prob[-1] == 0
    assert all(prob[j]-2*prob[j+1] == 2*d for j in range(1,M+1))


def main():
    for M in [*range(1,33),52,64,128]:
        iid = F(comb(2*(M//2), M//2), 2*4**(M//2))
        assert one_step(protocol(M,"iid",False)) == iid
        assert one_step(protocol(M,"iid",True)) == iid/2
        assert one_step(protocol(M,"flat",False)) == F(1,2*M)
        geo = protocol(M,"geo",True)
        assert one_step(geo) == F(1,4*(2**M-1))
        assert one_step(geo,leak=True) == F(3,8)
        fair = protocol(M, "fair", True)
        assert one_step(fair) == F(1, 2**(M+1))
        assert one_step(fair,leak=True) == F(3,8)
        quantum_test(M)
    for M,T in product(range(1,7), range(1,6)):
        flat = protocol(M,"flat",False)
        df, ff = enumerate_history(flat,T)
        assert ff <= df == reverse_exit(M,T) and df**2 <= F(2*T,M*M)
        geo = protocol(M,"geo",True)
        dg, fg = enumerate_history(geo,T)
        assert fg <= dg <= T*one_step(geo)
        fair = protocol(M,"fair",True)
        assert enumerate_history(fair,T)[0] <= T*one_step(fair)
    print("PASS: exact marginal, rates, trace distances, initial-record attack,")
    print("      quantum test saturation, multi-round enumeration, reverse walk.")
    print("M    iid_full     flat_full    iid_binary   geo_binary")
    for M in [1,2,4,8,16,32,52]:
        values = [one_step(protocol(M,p,c)) for p,c in
                  [("iid",False),("flat",False),("iid",True),("geo",True)]]
        print(f"{M:<4} "+" ".join(f"{float(d):.6g}".ljust(12) for d in values))
    print("M=4, exact T-round joint distances (full, binary)")
    for T in range(1,6):
        print(T, reverse_exit(4,T), enumerate_history(protocol(4,"geo",True),T)[0])
    print("M=52, T=10^6, binary hybrid upper bound:", float(F(10**6,4*(2**52-1))))
    print("M=52, T=100, full joint distance:", float(reverse_exit(52,100)))


if __name__ == "__main__":
    main()
