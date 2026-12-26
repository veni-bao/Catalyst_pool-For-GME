"""Rebuild all five figures and check numerical examples for XY催化激活_学术报告.md.
Run alongside the four original Python modules. Needs matplotlib and a Chinese font.
"""
from collections import Counter
from fractions import Fraction as F
from math import comb, isclose
from pathlib import Path
import csv
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import font_manager, patches
from matplotlib.ticker import PercentFormatter
from xy_frontier import optimal, rate_for_budget, best_reset_given_prior, caprate
from xy_resource import summary, geometric, evaluate
from verify_xy_uniform import full_iid, distances, full_range

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "docs" / "figures"
OUT.mkdir(parents=True, exist_ok=True)
fonts = {f.name for f in font_manager.fontManager.ttflist}
font = next((f for f in ["Microsoft YaHei","Noto Sans CJK SC","Source Han Sans SC","PingFang SC","SimHei"] if f in fonts),None)
if not font:
    raise SystemExit("Install a Chinese font such as Noto Sans CJK SC.")
ink,muted,grid = "#142E43","#496278","#D8E3EB"
teal,blue,red,gold = "#007D78","#385FAD","#BB492B","#9A6600"
plt.rcParams.update({"font.family":font,"font.size":12,"text.color":ink,
    "axes.labelcolor":muted,"xtick.color":muted,"ytick.color":muted,"axes.edgecolor":grid,
    "axes.spines.right":False,"axes.spines.top":False,"axes.titlesize":14,
    "axes.titleweight":"bold","axes.titlepad":12,"axes.labelpad":7,
    "axes.axisbelow":True,"grid.color":grid,"grid.linewidth":.75,
    "legend.frameon":False,"legend.fontsize":11,"lines.linewidth":2.5,
    "mathtext.fontset":"dejavusans","axes.unicode_minus":False})

def save(fig,name):
    fig.savefig(OUT/(name+".png"),dpi=180,bbox_inches="tight",pad_inches=.18,facecolor="white")
    plt.close(fig)

def draw_edges():
    fig,ax=plt.subplots(figsize=(12,3.65))
    ax.set(xlim=(0,12),ylim=(0,3.65),aspect="equal")
    ax.axis("off")
    for i,(title,note,col) in enumerate([("输入  X","A 与 B 共享一对",teal),("从池取出  Y","B 与 C 共享一对",blue),("成功载荷  G","B 拿到两个不同的粒子",ink)]):
        cx=[1.7,5.6,10.0][i]
        ax.text(cx,3.25,title,ha="center",color=col,weight="bold",fontsize=15)
        for j,lab in enumerate("ABC"):
            x=cx+1.18*(j-1)
            w=.9 if j==1 else .72
            ax.add_patch(patches.FancyBboxPatch((x-w/2,1.26),w,1.45,boxstyle="round,pad=0.04,rounding_size=.12",fc="#F0F5F8",ec="#C6D8E3"))
            ax.text(x,2.26,lab,ha="center",va="center",weight="bold")
        for left,right,c in [(cx-1.18,cx-.21,teal),(cx+.21,cx+1.18,blue)]:
            if (c==teal and i==1) or (c==blue and i==0):
                x=left if i==1 else right
                ax.text(x,1.69,r"$|0\rangle$",color=muted,ha="center",va="center")
                continue
            ax.plot([left,right],[1.69,1.69],color=c,lw=3)
            for x in [left,right]: ax.add_patch(patches.Circle((x,1.69),.13,color=c,zorder=4))
        ax.text(cx,.68,note,ha="center",color=muted)
        ax.text(cx,.14,[r"$AB\mid C$ 可分",r"$A\mid BC$ 可分","三个切口的秩为 2、4、2"][i],ha="center",color=col,weight="bold")
    ax.text(3.65,1.92,r"$\otimes$",fontsize=23,ha="center",va="center")
    ax.annotate("",(8.05,1.92),(7.28,1.92),arrowprops=dict(arrowstyle="->",color=ink,lw=2))
    save(fig,"01_edges")

def history():
    m=99
    L=m+1
    w=Counter({(0,0,0):1})
    ns=list(range(1,101))
    eps,ind=[],[]
    for n in ns:
        nxt=Counter()
        for (x,lo,hi),count in w.items():
            nxt[x-1,min(x-1,lo),hi]+=count
            nxt[x+1,lo,max(x+1,hi)]+=count
        w=nxt
        total=sum(count*r*(2*L-r-1) for (_,lo,hi),count in w.items() for r in [min(hi-lo,L)])
        e=F(total,L*L*2**n)
        d=full_iid(m,n)
        if n in (1,4,9,16): assert distances(m,n)[:2]==(e,d)
        if n==100: assert e==full_range(m,n)
        eps.append(float(e))
        ind.append(float(d))
    fig,ax=plt.subplots(figsize=(10.8,4.7))
    ax.set_title("均匀池 · 99 格 · 完整输出",loc="left")
    ax.grid(axis="y")
    ax.plot(ns,ind,color=red,label=r"$D_N$   同时要求各轮独立")
    ax.plot(ns,eps,color=teal,label=r"$\epsilon_N$   只要求与末池解耦")
    ax.plot(ns,[1-(m/L)**i for i in ns],color=red,ls="--",alpha=.75,lw=1.5,label=r"$1-(99/100)^N$   独立性误差下界")
    for data,color in [(eps,teal),(ind,red)]:
        ax.scatter([16,100],[data[15],data[-1]],s=34,c=color,zorder=5)
        ax.text(102,data[-1],f"{data[-1]:.4f}",va="center",color=color,weight="bold")
    ax.set(xlim=(0,113),ylim=(0,.76),xlabel="运行轮数  N",ylabel="迹距离",xticks=[1,16,40,60,80,100])
    ax.legend(loc="upper left")
    save(fig,"02_history")

def shapes():
    fig,axs=plt.subplots(2,2,figsize=(11.4,6.5),sharex=True,layout="constrained")
    for ax,p,color,tag in zip(axs.flat,[F(1,4),F(2,5),F(9,20),F(8,17)],[teal,blue,red,muted],
                              ["几何尾部","尾部变缓","前三档等高","全部等高"]):
        d,pi,x=optimal(16,p)
        ax.grid(axis="y")
        ax.bar(range(17),list(map(float,pi)),color=color,width=.79)
        ax.set_title(f"成功率 {float(p):.2%}   ·   {tag}",loc="left",color=color,fontsize=13)
        ax.set(xticks=range(0,17,2),xlim=(-.8,16.8),ylim=(0,float(pi[0])*1.36))
        ax.yaxis.set_major_formatter(PercentFormatter(1,decimals=0))
        ax.text(.98,.95,"最小关联  "+("%.3g"%float(d)),va="top",ha="right",transform=ax.transAxes,color=ink,fontsize=11)
    for ax in axs[1]: ax.set_xlabel("库存  k")
    for ax in axs[:,0]: ax.set_ylabel("稳态概率")
    save(fig,"03_prior")

def compare():
    m=16
    for pi in ([F(comb(m,k),2**m) for k in range(m+1)],[F(1,m+1)]*(m+1),
               [F(1,2*m)]+[F(1,m)]*(m-1)+[F(1,2*m)], optimal(m,F(1,4))[1],optimal(m,F(2,5))[1]):
        print("prior",*(float(x) for x in [caprate(pi)]+[best_reset_given_prior(pi,a)[0] if a<=2*caprate(pi) else -1 for a in (F(1,2),F(4,5))]))
    print("Max p at M=16:",*[float(rate_for_budget(16,F(1,1000),full)) for full in (False,True)])
    fig,(a,b)=plt.subplots(1,2,figsize=(12,5.1),layout="constrained")
    ms=list(range(1,21))
    a.set_title("A    固定成功率 25% · 仅看成败",loc="left",fontsize=13)
    a.semilogy(ms,[comb(2*(i//2),i//2)/(4*4**(i//2)) for i in ms],color=blue,label="独立槽位，随机抽一格")
    a.semilogy(ms,[.5/(i+1) for i in ms],color=gold,ls="--",label="均匀库存，限速")
    a.semilogy(ms,[float(optimal(i,F(1,4))[0]) for i in ms],color=teal,label="最优库存",marker="o",ms=4)
    a.set(xticks=[1,4,8,12,16,20],xlabel="容量  M",ylabel="单轮迹距离（对数轴）",ylim=(1e-7,1))
    a.scatter([8],[1/1020],s=62,color=red,zorder=5)
    a.annotate("8 格达标",(8,1/1020),(2,6e-5),arrowprops=dict(arrowstyle="->",color=red),color=red)
    a.legend(loc="lower left")
    ps=[F(i,400) for i in range(80,189)]+[F(8,17)]
    b.set_title("B    固定容量 16 格 · 分别优化",loc="left",fontsize=13)
    for full,col,name in [(True,red,"四种输出全保留"),(False,teal,"仅看成败")]:
        b.semilogy(list(map(float,ps)),[float(optimal(16,p,full)[0]) for p in ps],color=col,label=name)
    b.set(xticks=[.20,.25,.30,.35,.40,.45],xlabel="成功率  p",ylim=(1e-7,1))
    b.xaxis.set_major_formatter(PercentFormatter(1,decimals=0))
    p=float(rate_for_budget(16,F(1,1000)))
    b.scatter([p],[1e-3],s=62,c=red,zorder=4)
    b.annotate("35.86%",(p,1e-3),(.38,4e-5),arrowprops=dict(arrowstyle="->",color=red),color=red)
    b.legend(loc="lower right")
    for ax in (a,b):
        ax.grid(axis="y")
        ax.axhline(1e-3,color=muted,ls=":",lw=1.5,zorder=0)
        ax.set_yticks([10.**(-j) for j in range(8)],labels=[r"$10^{"+str(-j)+"}$" for j in range(8)])
    save(fig,"04_capacity")

def costs():
    p=F(1,4)
    eps=F(1,1000)
    assert summary(7,p,eps) is None
    data=[summary(m,p,eps) for m in range(8,25)]
    assert all(row[3]=="tight" for row in data)
    with (ROOT/"data"/"xy_cost.csv").open(encoding="utf-8-sig") as f:
        table={int(r["M"]):r for r in csv.DictReader(f) if float(r["p"])==.25 and float(r["epsilon_max"])==.001}
    for row in data:
        assert isclose(row[6],float(table[row[0]]["lost_per_success"]),abs_tol=1e-11)
    for lam in (.05,.018,.003):
        print("lambda",lam,"M",min(data[:9],key=lambda r:lam*r[0]+r[5])[0])
    plan=geometric(12,p,F(3,20))
    print("M=12, simple",float(evaluate(*plan)),float(sum(k*t for k,t in enumerate(plan[0]))/p),float(2*p/(1-F(5,8)**12)))
    fig,axs=plt.subplots(1,2,figsize=(11.6,4.5),layout="constrained")
    for ax,idx,col,title,lim in zip(axs,[6,9],[teal,blue],["A    每次成功丢弃的 Bell 对数","B    存入后平均等待的轮数"],[1.18,22]):
        ax.set_title(title,loc="left")
        ax.plot([r[0] for r in data],[r[idx] for r in data],color=col,marker="o",ms=4)
        ax.grid(axis="y")
        ax.set(xticks=range(8,25,4),xlim=(7,25),ylim=(0,lim),xlabel="容量  M")
        for i in [0,4,8,16]:
            x,y=data[i][0],data[i][idx]
            ax.text(x,y+lim*.042,f"{y:.3f}" if idx==6 else f"{y:.2f}",ha="center",color=col,weight="bold",fontsize=11)
    save(fig,"05_cost")

if __name__=="__main__":
    draw_edges()
    history()
    shapes()
    compare()
    costs()
    print("5 figures verified",OUT)
