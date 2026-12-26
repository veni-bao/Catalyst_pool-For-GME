"""Resource trade-offs in the stationary XY pool.
Counts refer to Bell pairs, not dissipated energy or physical reset pulses.
Python standard library for reports. Optional --check also uses SciPy and NumPy.
"""
from fractions import Fraction as F
from math import comb
import argparse, csv
from pathlib import Path
from xy_frontier import optimal, rate_for_budget

def family(m, p):
    """Smallest binary correlation; feasible with erasing unused X only."""
    return optimal(m, p, full=False)

def lower(m,p,r):
    """Universal lower bound if the extra output is X, Y or common blank."""
    z = p/(p+r)
    if z == 1:
        return 2*p/m
    return 2*p*z**m*(1-z)/(1-z**m)

def geometric(m,p,r):
    """Exact construction at admissible rational p,r. ex and ey are joint masses."""
    a,b = 2*p,2*(p+r)
    z = a/b
    if not (0<a<b<=1 and z**m<=1-a):
        raise ValueError('Outside the certified geometric regime')
    s = sum(z**j for j in range(m))
    pi = [1-z]+[z**k/s for k in range(1,m+1)]
    return pi,[b*v for v in pi[1:]],[r]+[F(0)]*m,[F(0)]*(m+1)

def blocks(pi,x,ex,ey):
    """Columns S, common blank, retained X, retained Y. Rows are final levels."""
    return [(g/2,h/2+i+j,(v-h)/2-i,(v-g)/2-j)
            for v,g,h,i,j in zip(pi,list(x)+[F(0)],[F(0)]+list(x),ex,ey)]

def evaluate(pi,x,ex,ey):
    rows=blocks(pi,x,ex,ey)
    assert sum(pi)==1 and min(pi)>=0 and min(ex+ey)>=0
    assert all(min(row)>=0 and sum(row)==v for v,row in zip(pi,rows))
    q=list(map(sum,zip(*rows)))
    p=q[0]
    d=sum(abs(w-v*t) for v,row in zip(pi,rows) for w,t in zip(row,q))/2
    assert q==[p,p+sum(ex+ey),F(1,2)-p-sum(ex),F(1,2)-p-sum(ey)]
    if p:
        assert d>=lower(len(pi)-1,p,sum(ex+ey))
    return d

def erase_x(pi,x,t=F(1)):
    return [t*(u-v)/2 for u,v in zip(pi,[F(0)]+list(x))]

def erase_y(pi,x,t=F(1)):
    return [t*(u-v)/2 for u,v in zip(pi,list(x)+[F(0)])]

def report(m,p,eps):
    """Return certified minimum, or a rigorous interval [lo,hi] and feasible policy.
    Each plan is (pi,x,discardX_joint,discardY_joint).
    """
    if not (0<p<F(1,2) and 0<eps<=1 and m>=1):
        raise ValueError('Require 0<p<1/2, 0<eps<=1, M>=1')
    if p>F(m,2*m+2): return None
    d0,pr,xr=family(m,p)
    if d0>eps: return None
    df,pf,xf=optimal(m,p,True)
    zeros=[F(0)]*(m+1)
    cap=F(1,2)-p
    if df<=eps: return F(0),F(0),(pf,xf,zeros,zeros),'no_discard'
    lo,hi=F(0),cap
    for _ in range(46):
        mid=(lo+hi)/2
        if lower(m,p,mid)>eps: lo=mid
        else: hi=mid
    if (p/(p+hi))**m<=1-2*p:
        return lo,hi,geometric(m,p,hi),'tight'
    # Outside the tight regime combine certified lower and achievable upper bounds.
    # At fixed pi,x and fixed depletion of unused X, TV is affine.
    options=[]
    for pi,x in ((pr,xr),(pf,xf)):
        A=sum(abs(u-2*p*v) for u,v in zip(x+[0],pi))/2
        B=sum(abs(u-2*p*v) for u,v in zip([0]+x,pi))/2
        if A<=eps:
            t=max(F(0),1-(eps-A)/B) if B else F(0)
            options.append((t*cap,(pi,x,erase_x(pi,x,t),zeros)))
    cost,plan=min(options,key=lambda t:t[0])
    return lo,cost,plan,'bounds'

def summary(m,p,eps):
    r=report(m,p,eps)
    if r is None:return None
    low,high,(pi,x,ex,ey),kind=r
    d=evaluate(pi,x,ex,ey)
    assert low<=high and d<=eps and sum(ex+ey)==high
    mean=sum(k*v for k,v in enumerate(pi))
    return [m,float(p),float(eps),kind,float(low),float(high),float(high/p),
            float(1-2*p-high),float(mean),float(mean/p),float(d)]

def families(m):
    """Each native rule has its own success rate. Last column fixes the binary budget."""
    u=F(m,2*m+2)
    iid=F(comb(2*(m//2),m//2),4*4**(m//2))
    return [m,float(u),float(F(m,(m+1)**2)),float(iid),float(F(1,4*(2**m-1))),
            float(F(1,2*m)),float(rate_for_budget(m,F(1,1000)))]

def write_csv():
    out=Path(__file__).resolve().parents[1] / 'data'
    out.mkdir(exist_ok=True)
    with (out/'xy_capacity.csv').open('w',newline='',encoding='utf-8-sig') as f:
        w=csv.writer(f)
        w.writerow(['M','uniform_p','uniform_binary','iid_binary_p25','geo_binary_p25',
                    'best_full_p25','best_p_at_binary_1e-3'])
        for m in range(1,33):w.writerow(families(m))
    with (out/'xy_cost.csv').open('w',newline='',encoding='utf-8-sig') as f:
        w=csv.writer(f)
        w.writerow(['M','p','epsilon_max','certificate','r_lower','r_achieved','lost_per_success',
                    'kept_per_round','mean_inventory','mean_rounds_stored','epsilon_achieved'])
        for p in map(F,['.2','.25','.3','.35','.4','.45']):
            for e in map(F,['.01','.001','.0001','1e-6']):
                for m in range(1,33):
                    row=summary(m,p,e)
                    if row:w.writerow(row)

def fixed_split_lp(m,p,rx,ry):
    """Independent LP with aggregate erasures fixed; optimizer can choose levels."""
    import numpy as np
    from scipy.optimize import linprog
    n=m+1
    I=np.eye(8*n)
    pi,up,ex,ey=np.split(I[:4*n],4)
    dn=np.roll(up,1,axis=0)
    g=up/2
    d=dn/2+ex+ey
    x=(pi-dn)/2-ex
    y=(pi-up)/2-ey
    rows=[-x,-y]
    for j,(block,rate) in enumerate(zip([g,d,x,y],[p,p+rx+ry,.5-p-rx,.5-p-ry])):
        diff=block-rate*pi
        z=I[(4+j)*n:(5+j)*n]
        rows.extend([diff-z,-diff-z])
    A=np.vstack(rows)
    B=np.vstack([pi.sum(axis=0),up.sum(axis=0),up[-1],ex.sum(axis=0),ey.sum(axis=0)])
    sol=linprog(I[4*n:].sum(axis=0)/2,A_ub=A,b_ub=np.zeros(len(A)),A_eq=B,
        b_eq=[1,2*p,0,rx,ry],method='highs',
        options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
    if not sol.success:raise RuntimeError(sol.message)
    return sol.fun

def check():
    native=geo=lp=plans=0
    worst=0.
    for m in range(1,17):
        for j in range(1,11):
            p=F(m,2*m+2)*j/10
            for full in [False,True]:
                _,pi,x=optimal(m,p,full)
                zeros=[F(0)]*(m+1)
                A=evaluate(pi,x,erase_x(pi,x),zeros)
                assert A==evaluate(pi,x,erase_x(pi,x),erase_y(pi,x))
                D=evaluate(pi,x,zeros,zeros)
                assert A<=D
                for t in [F(1,4),F(1,2),F(3,4)]:
                    assert evaluate(pi,x,erase_x(pi,x,t),zeros)==t*A+(1-t)*D
                native+=1
        for p in map(F,['.2','.25','.35','.4']):
            if p>F(m,2*m+2):continue
            for t in map(F,['.1','.25','.5','.75','1']):
                r=t*(F(1,2)-p)
                ok=(p/(p+r))**m<=1-2*p
                lb=lower(m,p,r)
                if ok:
                    assert evaluate(*geometric(m,p,r))==lb
                    geo+=1
                if m<=10:
                    for y in [F(0),F(1,5),F(1,2),F(1)]:
                        v=fixed_split_lp(m,float(p),float(r*(1-y)),float(r*y))
                        assert v+2e-8>=float(lb)
                        if y==0 and ok:
                            worst=max(worst,abs(v-float(lb)))
                            assert abs(v-float(lb))<2e-8
                        lp+=1
            for e in map(F,['.001','.01','.05','.15']):
                row=summary(m,p,e)
                if row:plans+=1
    print(f'PASS {native} exact selective reset tests; {geo} exact geometric constructions; '
          f'{plans} feasible budget plans; {lp} independent LPs; max tight gap {worst:.3g}')

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--p',type=F,default=F('.25'))
    a.add_argument('--eps',type=F,default=F('.001'))
    a.add_argument('--M',type=int,help='inspect policy at one capacity')
    a.add_argument('--check',action='store_true')
    a.add_argument('--csv',action='store_true')
    args=a.parse_args()
    if args.check:check()
    if args.csv:write_csv()
    print('M  certificate   r_lower   r_achieved  lost/success  kept/round  mean_K  wait  D')
    for m in ([args.M] if args.M else [2,4,6,8,9,10,12,16,20,24,32]):
        row=summary(m,args.p,args.eps)
        if not row:
            print(m,'infeasible')
            continue
        print(m,row[3],*(f'{x:.9g}' for x in row[4:]))
        if args.M:
            pi,x,ex,ey=report(m,args.p,args.eps)[2]
            print('k   pi   take_given_X   store_given_Y   erase_given_X   erase_given_Y')
            for k,v in enumerate(pi):
                if not v:continue
                vals=[v,(x[k-1] if k else 0)/v,(x[k] if k<m else 0)/v,2*ex[k]/v,2*ey[k]/v]
                print(k,*(f'{float(w):.12g}' for w in vals))
