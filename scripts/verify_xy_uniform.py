"""Exact checks for the uniform XY reservoir. Only Python's standard library is used."""
from collections import Counter
from fractions import Fraction as F
from math import sqrt, isqrt

def distances(M, N, reset=False):
    """Compute the PDF leakage, distance to i.i.d. + pool, and output-only i.i.d. error.

    For each output word keep its vector of counts for all final inventories.
    A count is over equiprobable initial-level / input-word pairs.
    Merge words with equal counts AND equal i.i.d. weight, never different laws.
    """
    assert M >= 1 and N >= 1
    L = M+1
    states = Counter({((1,)*L, 0): 1})
    zeros = (0,)*M
    for t in range(N):
        new = Counter()
        for (v,r), times in states.items():
            # r counts g,d for the full output, or g alone after reset.
            g = v[1:]+(0,)
            d = (0,)+v[:-1]
            if any(g):
                new[g,r+1] += times
            if reset:
                # Failure combines d, e and f even when the final level coincides.
                fail = (v[0],)+d[1:-1]+(d[-1]+v[-1],)
                new[fail,r] += times
            else:
                if any(d):
                    new[d,r+1] += times
                if v[0]:
                    new[(v[0],)+zeros,r] += times
                if v[-1]:
                    new[zeros+(v[-1],),r] += times
        states = new
    corr = iid = output = 0
    levels = [0]*L
    for (v,r),times in states.items():
        s = sum(v)
        b = M**r * ((M+2)**(N-r) if reset else 1)
        # TV(P,Q)=1-sum min(P,Q) includes all missing words automatically.
        corr += times*sum(min(x*L,s) for x in v)
        iid += times*sum(min(x*L**N,b) for x in v)
        output += times*min(s*L**N, L*b)
        for j,x in enumerate(v):
            levels[j] += times*x
    assert levels == [2**N]*L
    eps = 1-F(corr,L*L*2**N)
    D = 1-F(iid,L*(2*L)**N)
    H = 1-F(output,L*(2*L)**N)
    assert H <= D <= eps + H and eps <= 2*D
    return eps,D,H

def full_range(M,N):
    """Independent calculation via the range of the free walk (p. 5)."""
    L = M+1
    w = Counter({(0,0,0):1})
    for _ in range(N):
        z = Counter()
        for (x,a,b),n in w.items():
            z[x-1,min(a,x-1),b] += n
            z[x+1,a,max(b,x+1)] += n
        w = z
    ans = 0
    for (_,a,b),n in w.items():
        r = min(b-a,L)
        ans += n*r*(2*L-r-1)
    return F(ans, L**2*2**N)

def full_iid(M,N):
    """Probability that i.i.d. labels and a uniform endpoint fail the reverse test."""
    L = M+1
    a = [1]*L
    for _ in range(N):
        a = [(M*a[j-1] if j else a[0]) + (M*a[j+1] if j<M else a[-1])
             for j in range(L)]
    return 1-F(sum(a),L*(2*L)**N)

def check(M,N):
    L = M+1
    full = distances(M,N)
    binary = distances(M,N,True)
    assert full[0] == full_range(M,N)
    assert full[1] == full_iid(M,N)
    assert full[1] >= 1-F(M,L)**N
    assert all(x >= y for x,y in zip(full,binary))
    if N == 1:
        assert full[0] == full[1] == F(2*M,L*L)
        assert binary[0] == binary[1] == F(M,L*L)
    x = sqrt(N)/L
    assert x/(2*sqrt(3))-x*x <= float(binary[0])+1e-14
    assert float(full[0]) <= 4*x+1e-14
    assert float(binary[1]) <= (2+1/sqrt(2))*x+1e-14
    return full,binary

if __name__ == "__main__":
    for m in range(1,9):
        for n in range(1,10):
            check(m,n)
    reported = {1:("0.01980","0.00990","0.00990"), 4:("0.04663","0.01909","0.01980"),
                9:("0.07632","0.03128","0.02970"), 16:("0.10572","0.04203","0.03960")}
    print("M=99, N | eps_full eps_reset sqrt(N)*eps1_reset | D_full D_reset | H_full H_reset")
    for n,values in reported.items():
        a,b = check(99,n)
        row = (a[0],b[0],F(isqrt(n)*99,10000),a[1],b[1],a[2],b[2])
        print(n, *(f"{float(x):.8f}" for x in row))
        # Positive exact half-ties on the printed page use round-half-up.
        assert all(int(x*100000 + F(1,2)) == int(F(y)*100000) for x,y in zip(row,values))
    print("M=99, N=100, full eps, D, lower bound for D:")
    print(float(full_range(99,100)), float(full_iid(99,100)), 1-(99/100)**100)
    print("PASS: all 12 numbers on p. 6, plus independent checks.")
