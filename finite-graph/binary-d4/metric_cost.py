#!/usr/bin/env python3
"""Exact weighted D4 price and actual optimal-width witness via graph metric.

Uses rational arithmetic (including decimal JSON tariffs) and no LP solver.
Computes the distance matrix, then min_W[s(A,B,W)+s(A,C,W)+s(B,C,W)]
with O(n^2) additions/comparisons after APSP. Recovers all nine logical
butterfly paths, packs separate lanes, verifies the actual local tensor,
and caps each original edge to width at most 4 by the binary theorem.
"""
from fractions import Fraction
from itertools import combinations,product
from collections import deque
import json,argparse
from construct import Graph,Constructor,Path,verify
from round_cost import rounded_plans,expand

def distances(n,E,w):
    d=[[None]*n for _ in range(n)]
    for i in range(n):
        d[i][i]=Fraction(0)
    for (u,v),x in zip(E,w):
        assert x>=0
        if d[u][v] is None or x<d[u][v]:
            d[u][v]=d[v][u]=x
    for k in range(n):
        for i in range(n):
            if d[i][k] is None:
                continue
            for j in range(n):
                if d[k][j] is None:
                    continue
                x=d[i][k]+d[k][j]
                if d[i][j] is None or x<d[i][j]:
                    d[i][j]=x
    return d

def metric_formula(d,T):
    A,B,C=T
    n=len(d)
    V=[v for v in range(n) if d[A][v] is not None]
    if not all(v in V for v in T):
        raise ValueError("terminals disconnected")
    best=None
    def median(a,b,c):
        return min((d[a][v]+d[b][v]+d[c][v],v) for v in V)
    for W in V:
        ua,U=median(A,B,W)
        va,VV=median(A,C,W)
        xa,X=median(B,C,W)
        cand=(ua+va+xa,U,VV,W,X)
        if best is None or cand<best:
            best=cand
    return best # value, four auxiliary vertices

def shortest_path(n,E,w,d,u,v):
    if u==v:
        return Path([u],[])
    g=Graph(n,E,[u,v,v])
    a=g.adj(g.V,g.E)
    # Tight directed arcs toward v telescope; BFS avoids zero-weight cycles.
    par={u:None}
    q=deque([u])
    while q:
        x=q.popleft()
        if x==v:
            break
        for y,e in a[x]:
            if d[y][v] is not None and d[x][v]==w[e]+d[y][v] and y not in par:
                par[y]=(x,e); q.append(y)
    assert v in par
    vs=[v]; es=[]
    x=v
    while x!=u:
        y,e=par[x]
        es.append(e); vs.append(y); x=y
    return Path(vs[::-1],es[::-1])

def metric_witness(n,E,weights,T):
    w=[Fraction(str(x)) for x in weights]
    assert len(E)==len(w)
    d=distances(n,E,w)
    opt,U,V,W,X=metric_formula(d,T)
    A,B,C=T
    roles=[(A,U),(A,V),(U,B),(V,C),(X,B),(X,C),(U,W),(V,W),(W,X)]
    wire_edges=[]; owners=[]; paths=[]
    for a,b in roles:
        p=shortest_path(n,E,w,d,a,b)
        pe=[]
        for e in p.e:
            pe.append(len(wire_edges))
            wire_edges.append(E[e])
            owners.append(e)
        paths.append(Path(p.v,pe))
    count=[0]*len(E)
    for i in owners:
        count[i]+=1
    assert sum(x*k for x,k in zip(w,count))==opt
    # Actual abstract butterfly predicate on physical packed lanes, allowing
    # all roles or arbitrary path intersections to share a physical vertex.
    g=Graph(n,wire_edges,T)
    obj=Constructor(g)
    z=[obj.wire_path(p) for p in paths]
    (au_a,au_u),(av_a,av_v),(ub_u,ub_b),(vc_v,vc_c),\
    (xb_x,xb_b),(xc_x,xc_c),(uw_u,uw_w),(vw_v,vw_w),(wx_w,wx_x)=z
    m=len(wire_edges)
    ax,ay,bx,by,cx,cy=range(m,m+6)
    obj.equation(A,au_a,ax); obj.equation(A,av_a,ay)
    obj.equal(U,[au_u,ub_u,uw_u]);obj.equal(V,[av_v,vc_v,vw_v])
    obj.equation(W,uw_w,vw_w,wx_w);obj.equal(X,[wx_x,xb_x,xc_x])
    obj.equation(B,ub_b,bx);obj.equation(B,xb_b,bx,by)
    obj.equation(C,vc_c,cy);obj.equation(C,xc_c,cx,cy)
    eq=obj.finalize()
    assert verify(g,eq)
    # Packing can use >2 lanes on an edge. The no-trit rounding theorem
    # gives an equally optimal capped plan; verify its concrete certificate.
    original=[2**k for k in count]
    plans,_,_=rounded_plans(n,E,original,T)
    plan=plans[0]
    assert all(x in (1,2,4) for x in plan)
    levels={1:0,2:1,4:2}
    assert sum(wi*levels[x] for wi,x in zip(w,plan))==opt
    h,_=expand(n,E,plan,T)
    c=Constructor(h)
    eq2=c.finish(); assert verify(h,eq2)
    return {"log2_price":str(opt),"auxiliary_vertices":[U,V,W,X],
            "uncapped_widths":original,"optimal_widths":plan,
            "packed_witness":{"n":n,"edges":wire_edges,"terminals":list(T),"equations":eq},
            "capped_witness":{"n":n,"edges":h.edges,"terminals":list(T),"equations":eq2}}

def constraints(n,E,T):
    # Enumerate small graph cut masks only for brute-force test oracle.
    ts=set(T)
    limits={}
    a=T[0]
    for c in product(range(2),repeat=n-1):
        cols=list(c);cols.insert(a,0)
        if len({cols[x] for x in ts})>=2:
            es=tuple(i for i,(u,v) in enumerate(E) if cols[u]!=cols[v])
            limits[es]=max(limits.get(es,0),2)
    if len(ts)==3:
        free=sorted(set(range(n))-ts)
        for c in product(range(3),repeat=len(free)):
            col=dict(zip(T,range(3)));col.update(zip(free,c))
            es=tuple(i for i,(u,v) in enumerate(E) if col[u]!=col[v])
            limits[es]=4
    # Sort small cuts first, fast failure.
    return sorted(limits.items(),key=lambda q:len(q[0]))

def brute_ilp(n,E,w,T):
    C=constraints(n,E,T)
    best=None
    for k in product((0,1,2),repeat=len(E)):
        value=sum(x*y for x,y in zip(w,k))
        if best is not None and value>=best:
            continue
        if all(sum(k[e] for e in s)>=lb for s,lb in C):
            best=value
    return best

def test():
    ncases=0
    for n in (3,4):
        Eall=list(combinations(range(n),2))
        for m in range(1<<len(Eall)):
            E=[e for i,e in enumerate(Eall) if (m>>i)&1]
            g=Graph(n,E,[0,1,2])
            if not any(set(range(n))==v for v,e in g.comps(g.V,g.E)):
                continue
            for w in ([1]*len(E),[(u*7+v*11+m)%5 for u,v in E]):
                obj=metric_witness(n,E,w,[0,1,2])
                assert Fraction(obj["log2_price"])==brute_ilp(n,E,w,[0,1,2])
                ncases+=1
    # Seven-vertex butterfly, symmetric and unequal tariffs; include zero.
    E=[(0,3),(0,4),(3,1),(4,2),(6,1),(6,2),(3,5),(4,5),(5,6)]
    fixtures=[
        (7,E,[2]*6+[1]*3,[0,1,2]),
        (7,E,[1]*9,[0,1,2]),
        (7,E,[4]*6+[0]*3,[0,1,2]),
        (7,E,[9,1,2,7,3,8,0,6,5],[0,1,2]),
        (3,[(0,1),(1,2),(0,2)],[0,4,5],[0,0,2]),
        (4,[(0,1),(0,1),(1,2),(0,2),(3,3)],[2,0,1,4,7],[0,1,2]),
        (2,[(0,1)],[10],[0,0,0]),
    ]
    for n,E,w,T in fixtures:
        obj=metric_witness(n,E,w,T)
        assert Fraction(obj["log2_price"])==brute_ilp(n,E,w,T)
        print("metric fixture",n,len(E),"cost",obj["log2_price"],"optimal widths",obj["optimal_widths"])
    print("metric formula equals exhaustive integer cut optimum, with both packed and capped concrete indicator certificates:",ncases,"small connected graph/tariff cases and",len(fixtures),"fixtures")

def main():
    p=argparse.ArgumentParser(__doc__)
    p.add_argument("--input",help="JSON n, edges, nonnegative rational weights, terminals")
    a=p.parse_args()
    if a.input:
        x=json.load(open(a.input),parse_float=Fraction)
        print(json.dumps(metric_witness(x["n"],x["edges"],x["weights"],x["terminals"]),indent=2))
    else:
        test()
if __name__=="__main__":
    main()
