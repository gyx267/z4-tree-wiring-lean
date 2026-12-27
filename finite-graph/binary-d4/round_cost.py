#!/usr/bin/env python3
"""Round product-cut-feasible arbitrary integer widths without increasing
the optimum nonnegative weighted log-cost.

Companion to Optimization.md. The algorithm emits TWO width{1,2,4}
plans whose edgewise geometric mean is no greater than the original widths.
Every plan is checked by the independent actual binary D4 indicator
constructor. Hence at least one costs no more for any nonnegative tariffs.
The finite validation is not a proof or general Lean theorem.
"""
from construct import Graph, Constructor, Path, verify
from itertools import combinations,product
import argparse,json

def lanes(d):
    assert d>=1
    return 0 if d==1 else 1 if d in (2,3) else 2

def expand(n,E,widths,T):
    edges=[]; owners=[]
    for i,((u,v),d) in enumerate(zip(E,widths)):
        if u!=v:
            for k in range(lanes(d)):
                edges.append((u,v)); owners.append(i)
    return Graph(n,edges,T),owners

def rounded_plans(n,E,D,T):
    assert len(E)==len(D) and all(d>=1 for d in D)
    g,owners=expand(n,E,D,T)
    upgrades=[set(),set()]
    active=set(T)
    comp=next((c for c in g.comps(g.V,g.E) if active<=c[0]),None)
    if comp is None:
        raise ValueError("terminals disconnected in binary rounding")
    stats={"central_bad":0,"articulations":0}
    def visit(V,EE,TT):
        if len(TT)<=2:
            return
        for v in sorted(V):
            pieces=g.comps(V-{v},{e for e in EE if v not in g.edges[e]})
            if len(pieces)<=1:
                continue
            stats["articulations"]+=1
            chosen=[p for p,_ in pieces if p&TT]
            if len(chosen)==1:
                W=chosen[0]|{v}
                visit(W,{e for e in EE if set(g.edges[e])<=W},TT)
                return
            for cv in chosen:
                W=cv|{v}
                visit(W,{e for e in EE if set(g.edges[e])<=W},(TT&W)|{v})
            return

        # 2-vertex-connected central piece. Get a common cycle unless
        # the theta construction already realizes the binary rounding.
        A,B,C=sorted(TT)
        p,q=g.vertex_fan(V,EE,A,{B},True)
        cycle=p.join(q.rev())
        if C not in cycle.v:
            p,q=g.vertex_fan(V,EE,C,set(cycle.v),False)
            fan=p.rev().join(q)
            x,y=fan.v[0],fan.v[-1]
            r,s=g.cycle_paths(cycle,x,y)
            arc=next((arc for arc in (r,s) if A in arc.v and B in arc.v),None)
            if arc is None:
                return # theta => binary good
            cycle=arc.join(fan.rev())
        AB,AC,BC=g.arcs(cycle,A,B,C)
        comps=g.comps(V,EE-set(cycle.e))
        # If immediate double-tree/butterfly pattern exists, every cut is
        # already good for rounded widths.
        for cv,ce in comps:
            if any(a in cv and cv&set(op.v) for a,op in ((A,BC),(B,AC),(C,AB))):
                return
            if all(cv&set(arc.v[1:-1]) for arc in (AB,AC,BC)):
                return

        sets=[]
        for a,b,c,p,left,right in ((A,B,C,AB,AC,BC),(A,C,B,AC,AB,BC),(B,C,A,BC,AB,AC)):
            ix={v:i for i,v in enumerate(p.v)}
            leftside=set(left.v)-{c}; rightside=set(right.v)-{c}
            constraints=[]
            for cv,ce in comps:
                h=cv&set(p.v)
                if not h:
                    continue
                l,r=min(ix[v] for v in h),max(ix[v] for v in h)
                sa=bool(cv&leftside); sb=bool(cv&rightside)
                assert not (sa and sb)
                constraints.append((l,r,sa,sb))
            allowed=[]
            for j,e in enumerate(p.e):
                if all((r<=j if sa else l>j if sb else not(l<=j<r))
                       for l,r,sa,sb in constraints):
                    allowed.append(e)
            if not allowed:
                return
            # Any valid AB cut is a single binary line, no twin may cross,
            # so the original capacity must be 2 or 3.
            assert all(D[owners[e]] in (2,3) for e in allowed)
            sets.append({owners[e] for e in allowed})
        # Product lower bound forces two trit-only permissible cut sets.
        stats["central_bad"]+=1
        trit_sets=[s for s in sets if all(D[i]==3 for i in s)]
        if len(trit_sets)<2:
            raise ValueError("product three-partition bound violated")
        assert not trit_sets[0]&trit_sets[1]
        upgrades[0].update(trit_sets[0]); upgrades[1].update(trit_sets[1])

    visit(*comp,active)
    assert not upgrades[0]&upgrades[1]
    base=[2**lanes(d) if u!=v else 1 for d,(u,v) in zip(D,E)]
    out=[]
    for s in upgrades:
        plan=base.copy()
        for i in s:
            assert D[i]==3
            plan[i]=4
        out.append(plan)
    assert all(d1*d2<=d*d for d1,d2,d in zip(*out,D))
    # Independent concrete realizability check for both resulting plans:
    for plan in out:
        h,_=expand(n,E,plan,T)
        obj=Constructor(h)
        eq=obj.finish()
        assert verify(h,eq)
    return out,upgrades,stats

def prod_cut_ok(n,E,D,T):
    """Independent exhaustive small-graph product-cut oracle."""
    T=set(T)
    if len(T)<=1:
        return True
    def cp(col,lb):
        p=1
        for (u,v),d in zip(E,D):
            if col[u]!=col[v]:
                p*=d
                if p>=lb:
                    return True
        return False
    a=min(T)
    for rest in product(range(2),repeat=n-1):
        col=list(rest); col.insert(a,0)
        if len({col[v] for v in T})>=2 and not cp(col,4):
            return False
    if len(T)==3:
        fixed=sorted(T); free=sorted(set(range(n))-T)
        for rest in product(range(3),repeat=len(free)):
            col=dict(zip(fixed,range(3))); col.update(zip(free,rest))
            if not cp(col,16):
                return False
    return True

def run_test():
    tested=feasible=upgraded=0
    hosts=[
        (4,list(combinations(range(4),2)),[0,1,2]),
        (5,[(0,3),(0,4),(3,4),(1,2),(3,1),(4,2)],[0,1,2]),
    ]
    for n,E,T in hosts:
        hgood=hbad=0
        for D in product((1,2,3,4),repeat=len(E)):
            tested+=1
            if not prod_cut_ok(n,E,D,T):
                continue
            hgood+=1; feasible+=1
            plans,upgrades,stats=rounded_plans(n,E,D,T)
            if upgrades[0]:
                hbad+=1; upgraded+=1
        print(f"host n={n} m={len(E)}: {4**len(E)} vectors; {hgood} product-feasible; {hbad} needed trit upgrades",flush=True)

    fixtures=[
        # Three edges per arc, two entire trit arcs force multi-edge upgrades.
        (9,[(i,(i+1)%9) for i in range(9)],[3]*6+[2]*3,[0,3,6]),
        # Articulation arms from each original terminal; arbitrary wider wires.
        (6,[(0,3),(1,4),(2,5),(3,4),(4,5),(5,3)],[5,8,7,3,3,2],[0,1,2]),
        # Parallel edges, loops, and an extra inactive edge; no trit restriction on unused data.
        (4,[(0,1),(0,1),(1,2),(1,2),(3,3),(2,3)],[3,2,2,2,7,1],[0,1,2]),
        (5,[(0,3),(0,4),(3,4),(1,2),(3,1),(4,2)],[2,2,2,2,3,3],[0,1,2]),
        # Repeated site: no three-partition condition.
        (3,[(0,1),(1,2)],[6,5],[0,0,2]),
    ]
    for n,E,D,T in fixtures:
        assert prod_cut_ok(n,E,D,T)
        plans,upgrades,stats=rounded_plans(n,E,D,T)
        print("fixture",n,len(E),"upgrades",sorted(upgrades[0]),sorted(upgrades[1]))
    print("total width vectors",tested,"product-feasible",feasible,"requiring upgrades",upgraded)
    print("both rounded plans checked as exact D4 constructions for every product-feasible vector and fixture")

def main():
    p=argparse.ArgumentParser(__doc__)
    p.add_argument("--input",help="JSON n, edges, widths, terminals satisfying product-cut conditions")
    a=p.parse_args()
    if a.input:
        x=json.load(open(a.input))
        out,u,s=rounded_plans(x["n"],x["edges"],x["widths"],x["terminals"])
        print(json.dumps({"plans":out,"upgrades":[sorted(z) for z in u],"statistics":s},indent=2))
    else:
        run_test()
if __name__=="__main__":
    main()
