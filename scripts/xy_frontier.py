"""Exact one-round frontiers for the stationary, nearest-neighbour XY pool.

Run: python scripts/xy_frontier.py --check
Plain examples and the exact solver use only the Python standard library.
The optional independent LP comparison additionally needs scipy and numpy.
"""
from fractions import Fraction as F
from argparse import ArgumentParser

def caprate(pi):
    """Maximum success rate for this prior. Adjacent flows saturate together."""
    return sum((min(i,j) for i,j in zip(pi,pi[1:])),F(0))/2

def best_reset_given_prior(pi, a):
    """a=2p. Return smallest binary correlation and one achieving edge vector."""
    if sum(pi)!=1 or min(pi)<0 or not 0<=a<=2*caprate(pi):
        raise ValueError('Invalid prior or unattainable rate')
    caps = [min(i,j) for i,j in zip(pi,pi[1:])]
    x = [min(c,a*pi[k]) for k,c in enumerate(caps)]
    left = a-sum(x)
    err = left
    for k,c in enumerate(caps):
        add = min(left,c-x[k])
        x[k] += add
        left -= add
    assert left==0
    return err,x

def fill(weights, cap, total):
    """Solve sum_i min(cap, d*weights[i]) = total exactly.
    Each weight is positive. A missing cap is represented by None.
    """
    remaining = sum(weights)
    for i,w in enumerate(sorted(weights,reverse=True)):
        d = total/remaining
        if cap is None or d*w <= cap:
            return d
        total -= cap
        remaining -= w
    raise ValueError('Cap is too small')

def optimal(M, p, full=False):
    """Return (D,pi,x), x[k] twice the stationary flow each way on k <-> k+1."""
    p = F(str(p))
    a = 2*p
    if M<1 or not 0<=a<=F(M,M+1):
        raise ValueError(f'Need M>=1 and 0<=p<={F(M,2*(M+1))}')
    if a==0:
        return F(0),[F(1)]+[F(0)]*M,[F(0)]*M
    c = 1-a
    if not full:
        w = [a**(k-M-1) for k in range(M+1)]
        d = fill(w,c,F(1))
        pi = [min(c,d*z) for z in w]
        x = pi[1:]
    else:
        weights = [min(F(1),1/(2*a**min(k+1,M-k))) for k in range(M)]
        d = fill(weights,c,a)
        x = [min(c,d*w) for w in weights]
        # Split any unused mass proportionally across feasible interior intervals.
        lo = [max(l,r) for l,r in zip(x,x[1:])]
        hi = [min(l,r)/a for l,r in zip(x,x[1:])]
        h = d/(2*a)
        slack = sum(hi)-sum(lo)
        t = (1-2*h-sum(lo))/slack if slack else F(0)
        assert 0<=t<=1
        pi = [h]+[l+t*(r-l) for l,r in zip(lo,hi)]+[h]
    return d,pi,x

def test_joint(M,p,full):
    """Reconstruct all four labeled output blocks, then take total variation."""
    d,pi,x = optimal(M,p,full)
    up = x+[F(0)]
    down = [F(0)]+x
    assert sum(pi)==1 and sum(x)==2*p
    assert all(0<=max(up[i],down[i])<=pi[i] for i in range(M+1))
    rows = []
    for k,v in enumerate(pi):
        # For fixed final k, incoming success, store, unused X, unused Y.
        block = [up[k]/2,down[k]/2,(v-down[k])/2,(v-up[k])/2]
        assert min(block)>=0 and sum(block)==v
        if not full:
            block = [block[0],sum(block[1:])]
        rows.append(block)
    rates = list(map(sum,zip(*rows)))
    assert rates[0]==p
    if full:
        assert rates==[p,p,F(1,2)-p,F(1,2)-p]
    tv = sum(abs(b-v*r) for v,row in zip(pi,rows) for b,r in zip(row,rates))/2
    assert tv==d
    if not full:
        assert d==best_reset_given_prior(pi,2*p)[0]
    return d

def independent_lp(m,a,full):
    """Optimize directly over pi, up and down flows without imposing symmetry.
    Do not enforce detailed balance. Only row, column and success constraints.
    """
    from scipy.optimize import linprog
    import numpy as np
    n=m+1
    b=4 if full else 2
    size=(3+b)*n
    I=np.eye(size)
    pi,u,v=I[:n],I[n:2*n],I[2*n:3*n]
    zero=np.zeros(size)
    g=np.vstack((v[1:],zero))
    s=np.vstack((zero,u[:-1]))
    X=pi/2-v
    Y=pi/2-u
    Q=[g,s,X,Y] if full else [g,s+X+Y]
    rates=[a/2,a/2,(1-a)/2,(1-a)/2] if full else [a/2,1-a/2]
    A=[-X,-Y]
    eq=np.vstack([pi.sum(axis=0),u[-1],v[0],v.sum(axis=0),g+s+X+Y-pi])
    for j,(arr,r) in enumerate(zip(Q,rates)):
        z=I[(3+j)*n:(4+j)*n]
        A.extend([arr-r*pi-z,r*pi-arr-z])
    A=np.vstack(A)
    obj=I[3*n:].sum(axis=0)/2
    res=linprog(obj,A_ub=A,b_ub=np.zeros(len(A)),A_eq=eq,
                b_eq=[1,0,0,a/2]+[0]*n,method='highs',
                options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
    if not res.success:
        raise RuntimeError(res.message)
    return res.fun

def checks():
    runs=lp_runs=0
    worst=0.
    for m in [*range(1,17),32,52,99]:
        pmax=F(m,2*(m+1))
        assert caprate([F(1,m+1)]*(m+1))==pmax
        assert optimal(m,F(1,4))[0]==F(1,4*(2**m-1))
        assert optimal(m,F(1,4),True)[0]==F(1,2*m)
        assert optimal(m,pmax)[0]==F(m,(m+1)**2)
        assert optimal(m,pmax,True)[0]==F(2*m,(m+1)**2)
        for full in [False,True]:
            prev=-1
            for j in range(41):
                p=pmax*j/40
                d=test_joint(m,p,full)
                assert d>prev
                prev=d
                runs+=1
                if m<=12 and j%2==0:
                    err=abs(independent_lp(m,float(2*p),full)-float(d))
                    assert err<2e-8,(m,p,d,err)
                    worst=max(worst,err)
                    lp_runs+=1
    print(f'PASS {runs} exact joint tests, {lp_runs} independent LPs, max abs gap {worst:.3g}')

def rate_for_budget(m,eps,full=False):
    """Bisection to 40 binary digits, rounding down to a feasible rate."""
    lo,hi=F(0),F(m,2*(m+1))
    if eps<0: raise ValueError('negative budget')
    if optimal(m,hi,full)[0]<=eps: return hi
    for _ in range(40):
        mid=(lo+hi)/2
        if optimal(m,mid,full)[0]<=eps: lo=mid
        else: hi=mid
    return lo

if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--check',action='store_true')
    parser.add_argument('--M',type=int,default=16)
    parser.add_argument('--p',type=F,help='fraction or decimal, e.g. 2/5')
    parser.add_argument('--budget',type=F,help='one-step trace distance budget')
    parser.add_argument('--full',action='store_true',help='retain four labeled outputs')
    args=parser.parse_args()
    if args.check: checks()
    m=args.M
    cap=F(m,2*(m+1))
    p=args.p
    if args.budget is not None: p=rate_for_budget(m,args.budget,args.full)
    if p is None:
        print('M =',m,'   p      reset_err      full_err    mean_reset')
        for r in sorted(set([F(1,4),F(3,10),F(7,20),F(2,5),F(9,20),F(47,100),cap])):
            if r>cap: continue
            d,pi,_=optimal(m,r)
            mean=sum(k*z for k,z in enumerate(pi))
            print(f'{float(r):.8f} {float(d):.8g} {float(optimal(m,r,True)[0]):.8g} {float(mean):.6g}')
    else:
        d,pi,x=optimal(m,p,args.full)
        print(f'M={m}, p={float(p):.12g}, D={float(d):.12g}, full={args.full}')
        print('k    prior     use_if_X    store_if_Y')
        for k,z in enumerate(pi):
            use=x[k-1]/z if z and k else 0
            store=x[k]/z if z and k<m else 0
            print(f'{k:3d}  {float(z):.9g}    {float(use):.9g}     {float(store):.9g}')
