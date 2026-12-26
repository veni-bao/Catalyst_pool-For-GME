"""Stationary waiting times and an observable lower bound on output/pool TV.

Plain Python, no Monte Carlo. A round is one accepted input, not a physical
attempt. Test data are scenario parameters, not hardware measurements.
"""
from fractions import Fraction as F
from math import isclose
from pathlib import Path
import argparse
import csv

from xy_resource import geometric, report


def conditional(m, k, down, up, order, gamma):
    """Return mean, probability generating function, and survival vector.

    Reverse a success from final level k. Start with k+1 pairs. In FIFO,
    the delivered pair is reached after k+1 reverse removals, each with
    probability down, regardless of later arrivals. In LIFO it is at the
    top immediately and we wait until the reverse walk first hits k.
    """
    if order == "FIFO":
        mean = (k+1)/down
        pgf = (gamma*down/(1-gamma*(1-down)))**(k+1)
        mass = [0.]*k + [1.]
    else:
        mean, pgf = 0., 0.
        for i in range(m, k, -1):
            birth = up if i < m else 0.
            mean = (1 + birth*mean)/down
            pgf = gamma*down/(1-gamma*(1-down-birth + birth*pgf))
        mass = [1.] + [0.]*(m-k-1)

    # Independent stepwise transient recursion. Index 0 is one removal
    # away from absorption. Verify the two analytic moments above.
    surv = [1.]
    pgf_check = 0.
    while surv[-1] > 1e-15:
        pgf_check += gamma**len(surv) * down*mass[0]
        nxt = [0.]*len(mass)
        for j, v in enumerate(mass):
            birth = up if order == "LIFO" and j+1 < len(mass) else 0.
            if j:
                nxt[j-1] += down*v
            if birth:
                nxt[j+1] += birth*v
            nxt[j] += (1-down-birth)*v
        mass = nxt
        surv.append(sum(mass))
        if len(surv) > 100000:
            raise RuntimeError("survival series did not converge")
    assert isclose(mean, sum(surv), rel_tol=1e-10)
    assert isclose(pgf, pgf_check, abs_tol=1e-12)
    return mean, pgf, surv


def calculate(m, r, order, gamma=0.99, f0=0.9715):
    p = F(1, 4)
    pi, x, _, _ = geometric(m, p, r)
    assert order in ("FIFO", "LIFO") and 0 <= gamma <= 1 and 0.25 <= f0 <= 1
    weights = [float(v/(2*p)) for v in x]  # P(K'=k | g)
    stats = [conditional(m, k, float(p+r), float(p), order, gamma)
             for k in range(m)]
    mean = sum(w*s[0] for w, s in zip(weights, stats))
    assert isclose(mean, float(sum(k*t for k, t in enumerate(pi))/p), rel_tol=1e-12)
    tail = [0.]*max(len(s[2]) for s in stats)
    for w, s in zip(weights, stats):
        for t, mass in enumerate(s[2]):
            tail[t] += w*mass
    def quantile(q):
        return next(t for t, s in enumerate(tail) if s <= 1-q+1e-13)

    # Independent isotropic links. Only stored Y loses visibility.
    cond_fid = [f0*(0.25+(f0-0.25)*s[1]) for s in stats]
    fid = sum(w*f for w, f in zip(weights, cond_fid))
    # Read k, and distinguish failure, success with projection G, and
    # success outside G. Use ACTUAL marginals on both sides of product.
    tv = 0.
    for k, pk in enumerate(pi):
        dg = float(p)*((weights[k] if k < m else 0.)-float(pk))
        passed = weights[k]*cond_fid[k] if k < m else 0.
        delta = float(p)*(passed-float(pk)*fid)
        if k == 0:
            event = abs(delta)
        tv += 0.5*(abs(delta)+abs(dg-delta)+abs(dg))
    assert tv+1e-14 >= max(event, float(2*p*pi[-1]))
    if gamma == 1:
        assert isclose(tv, float(2*p*pi[-1]), abs_tol=1e-12)
    return dict(M=m, discard=float(r), order=order, gamma=gamma, F0=f0,
                mean_W=mean, P95_W=quantile(.95), P99_W=quantile(.99),
                Pr_W_gt_20=tail[20] if len(tail)>20 else 0.,
                F_G=fid, empty_event=event, measured_TV=tv,
                ideal_TV=float(2*p*pi[-1]))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--csv", action="store_true")
    opts = ap.parse_args()
    rows = []
    for m in (8, 12, 16):
        lo, hi, _, kind = report(m, F(1, 4), F(1, 1000))
        assert kind == "tight" and hi-lo < F(1, 10**13)
        for r in ([hi, F(3, 20)] if m == 12 else [hi]):
            for order in ("FIFO", "LIFO"):
                for gamma in (1., .9999, .999, .99, .97, .95, .90):
                    v = calculate(m, r, order, gamma)
                    rows.append(v)
                    if gamma == .99:
                        print("M={M:2} r={discard:.5f} {order} mean={mean_W:.4f} "
                              "p95={P95_W} p99={P99_W} tail20={Pr_W_gt_20:.6f} "
                              "F={F_G:.7f} event={empty_event:.8f} TV={measured_TV:.8f}".format(**v))
    if opts.csv:
        target = Path(__file__).resolve().parents[1]/"data"/"hardware_sensitivity.csv"
        target.parent.mkdir(exist_ok=True)
        with target.open("w", newline="", encoding="utf-8-sig") as stream:
            w = csv.DictWriter(stream, fieldnames=rows[0].keys())
            w.writeheader()
            w.writerows(rows)


if __name__ == "__main__":
    main()
