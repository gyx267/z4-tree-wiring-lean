#!/usr/bin/env python3
"""Constructive check of the three-terminal *binary-capacity* D4 theorem.

No third-party packages. Edge IDs distinguish parallel edges.  The constructor
uses maxflow, articulation reduction, and the common-cycle argument in README.
It emits local Boolean linear equations; its independent certificate checker
validates locality and the exact diagonal support/unique assignment by GF(2)
rank, not merely the cut inequalities.  Vertex labels are 0,...,n-1.
All arithmetic in a Boolean equation is on bit labels, NOT the coefficient
ring of the tensor.  The local tensors are 0/1 indicators over any semiring.
"""
from collections import deque, Counter
from itertools import combinations, product
import argparse
import json

class Path:
    def __init__(self, v, e):
        self.v = tuple(v)
        self.e = tuple(e)
        assert len(self.v) == len(self.e) + 1

    def rev(self):
        return Path(self.v[::-1], self.e[::-1])

    def cut(self, x):
        i = self.v.index(x)
        return Path(self.v[:i+1], self.e[:i]), Path(self.v[i:], self.e[i:])

    def join(self, other):
        assert self.v[-1] == other.v[0]
        return Path(self.v + other.v[1:], self.e + other.e)

    def __repr__(self):
        return f"Path({self.v}, {self.e})"

class Flow:
    # Distinguish every directed arc and its own residual inverse.
    def __init__(self):
        self.a = []
        self.adj = {}

    def add(self, u, v, cap, tag=None):
        k = len(self.a)
        self.a.append([u, v, cap, 0, tag])
        self.adj.setdefault(u, []).append((k, 1))
        self.adj.setdefault(v, []).append((k, -1))
        return k

    def augment(self, s, t):
        par = {s: None}
        q = deque([s])
        while q:
            u = q.popleft()
            if u == t:
                break
            for i, d in self.adj.get(u, ()):
                a, b, c, f, _ = self.a[i]
                v = b if d == 1 else a
                residual = c - f if d == 1 else f
                if residual > 0 and v not in par:
                    par[v] = (i, d, u)
                    q.append(v)
        if t not in par:
            return False
        v = t
        while v != s:
            i, d, u = par[v]
            self.a[i][3] += d
            v = u
        return True

    def extract(self, s, t):
        # Extract one positive-flow simple directed path (ignore circulation).
        par = {s: None}
        q = deque([s])
        while q:
            u = q.popleft()
            if u == t:
                break
            for i, d in self.adj.get(u, ()):
                if d != 1:
                    continue
                a, b, c, f, _ = self.a[i]
                if f > 0 and b not in par:
                    par[b] = (i, u)
                    q.append(b)
        assert t in par
        ans = []
        v = t
        while v != s:
            i, u = par[v]
            self.a[i][3] -= 1
            ans.append(i)
            v = u
        return [self.a[i] for i in ans[::-1]]

class Graph:
    def __init__(self, n, edges, terminals):
        self.V = set(range(n))
        self.edges = [tuple(e) for e in edges]
        self.E = {i for i, (u, v) in enumerate(self.edges) if u != v}
        self.terminals = tuple(terminals)
        assert len(terminals) == 3
        assert set(terminals) <= self.V
        assert all(u in self.V and v in self.V for u, v in edges)

    def other(self, e, v):
        a, b = self.edges[e]
        assert v == a or v == b
        return b if v == a else a

    def adj(self, V, E):
        a = {v: [] for v in V}
        for e in sorted(E):
            u, v = self.edges[e]
            assert u in V and v in V
            a[u].append((v, e))
            a[v].append((u, e))
        return a

    def comps(self, V, E):
        a = self.adj(V, E)
        left = set(V)
        result = []
        while left:
            x = min(left)
            left.remove(x)
            q = [x]
            ve, ed = {x}, set()
            for u in q:
                for v, e in a[u]:
                    ed.add(e)
                    if v in left:
                        left.remove(v)
                        ve.add(v)
                        q.append(v)
            result.append((ve, ed))
        return result

    def bfs_path(self, V, E, a, b):
        adj = self.adj(V, E)
        par = {a: None}
        q = [a]
        for u in q:
            if u == b:
                break
            for v, e in adj[u]:
                if v not in par:
                    par[v] = (u, e)
                    q.append(v)
        assert b in par
        v = b
        es, vs = [], [b]
        while v != a:
            u, e = par[v]
            es.append(e)
            vs.append(u)
            v = u
        return Path(vs[::-1], es[::-1])

    def minimal_tree(self, edge_set, terminals):
        # Build a BFS spanning tree of its connected component, then prune.
        V = set(terminals)
        for e in edge_set:
            V.update(self.edges[e])
        adj = self.adj(V, edge_set)
        root = terminals[0]
        par = {root: None}
        q = [root]
        tree = set()
        for u in q:
            for v, e in adj[u]:
                if v not in par:
                    par[v] = u
                    q.append(v)
                    tree.add(e)
        assert set(terminals) <= set(par)
        a = {v: set() for v in V}
        for e in tree:
            u, v = self.edges[e]
            a[u].add(e)
            a[v].add(e)
        marked = set(terminals)
        q = [v for v in V if v not in marked and len(a[v]) == 1]
        for u in q:
            if len(a[u]) != 1:
                continue
            e = next(iter(a[u]))
            v = self.other(e, u)
            tree.remove(e)
            a[u].remove(e)
            a[v].remove(e)
            if v not in marked and len(a[v]) == 1:
                q.append(v)
        return tree

    def two_anchor_paths(self, E, SA, SB, seed=None):
        assert SA and SB and not SA & SB
        f = Flow()
        s, t = ("source",), ("sink",)
        src = {a: f.add(s, a, 2) for a in sorted(SA)}
        snk = {b: f.add(b, t, 2) for b in sorted(SB)}
        dirs = {}
        for e in sorted(E):
            a, b = self.edges[e]
            for u, v in [(a, b), (b, a)]:
                if v not in SA and u not in SB:
                    dirs[e, u] = f.add(u, v, 1, e)
        if seed is not None:
            assert seed.v[0] in SA and seed.v[-1] in SB
            for i in (src[seed.v[0]], snk[seed.v[-1]]):
                f.a[i][3] = 1
            for u, e in zip(seed.v, seed.e):
                i = dirs[e, u]
                assert f.a[i][3] == 0
                f.a[i][3] = 1
            count = 1
        else:
            count = 0
        while count < 2:
            if not f.augment(s, t):
                return None
            count += 1
        if seed is not None:
            assert f.a[src[seed.v[0]]][3] >= 1
            assert f.a[snk[seed.v[-1]]][3] >= 1
        for e in E: # cancel antiparallel positive flow
            u, v = self.edges[e]
            if (e, u) in dirs and (e, v) in dirs:
                i, j = dirs[e, u], dirs[e, v]
                c = min(f.a[i][3], f.a[j][3])
                f.a[i][3] -= c
                f.a[j][3] -= c
        paths = []
        for _ in range(2):
            a = f.extract(s, t)
            edges = [row[4] for row in a[1:-1]]
            vertices = [a[0][1]] + [row[1] for row in a[1:-1]]
            paths.append(Path(vertices, edges))
        assert not set(paths[0].e) & set(paths[1].e)
        assert all(not set(p.v[1:-1]) & (SA | SB) for p in paths)
        return paths

    def vertex_fan(self, V, E, a, targets, shared_target=False):
        # Two internally vertex-disjoint paths from a to distinct targets,
        # except when shared_target=True, when both end at the single target.
        # Graph 2-vertex connectivity guarantees the needed maxflow.
        f = Flow()
        sink = ("sink",)
        for v in sorted(V):
            f.add((v,0), (v,1), 2 if v == a or (shared_target and v in targets) else 1)
        for e in sorted(E):
            x, y = self.edges[e]
            for u, v in [(x, y), (y, x)]:
                if u not in targets and v != a:
                    f.add((u,1), (v,0), 1, (e, u, v))
        for v in sorted(targets):
            f.add((v,1), sink, 2 if shared_target else 1)
        source = (a,1)
        assert f.augment(source, sink) and f.augment(source, sink)
        paths = []
        for _ in range(2):
            tagged = [row[4] for row in f.extract(source,sink) if row[4] is not None]
            paths.append(Path([a] + [v for e,u,v in tagged], [e for e,u,v in tagged]))
        assert not set(paths[0].e) & set(paths[1].e)
        assert not set(paths[0].v[1:-1]) & set(paths[1].v[1:-1])
        assert shared_target or paths[0].v[-1] != paths[1].v[-1]
        return paths

    @staticmethod
    def cycle_paths(cyc, x, y):
        vs, es = cyc.v[:-1], cyc.e
        assert cyc.v[0] == cyc.v[-1] and len(set(vs)) == len(vs)
        def along(a,b):
            i = vs.index(a)
            v,e = [a],[]
            while vs[i] != b:
                e.append(es[i])
                i = (i+1) % len(vs)
                v.append(vs[i])
            return Path(v,e)
        return along(x,y), along(y,x).rev()

    def arcs(self, cyc, A, B, C):
        def arc(x,y,z):
            p,q = self.cycle_paths(cyc,x,y)
            assert (z in p.v) != (z in q.v)
            return q if z in p.v else p
        return arc(A,B,C), arc(A,C,B), arc(B,C,A)

    def validate_path(self, p):
        assert len(set(p.v)) == len(p.v) and len(set(p.e)) == len(p.e)
        for u,v,e in zip(p.v,p.v[1:],p.e):
            assert set(self.edges[e]) == {u,v} and u != v

class Constructor:
    def __init__(self,g,chain=False):
        self.g = g
        self.m = len(g.edges)
        self.nvars = self.m+6
        self.loc = [set(e) for e in g.edges] + [{v} for v in g.terminals for _ in range(2)]
        self.eq = {v: [] for v in g.V}
        self.used = set()
        self.stats = Counter()
        self.chain = chain

    def temp(self, v):
        k = self.nvars
        self.nvars += 1
        self.loc.append({v})
        return k

    def equation(self,v,*bits):
        mask=0
        for b in bits:
            assert v in self.loc[b]
            mask ^= 1<<b
        if mask:
            self.eq[v].append(mask)

    def equal(self,v,bits):
        for i in range(1,len(bits)):
            self.equation(v,bits[0],bits[i])

    def two_trees(self, edge_sets, T, reason):
        assert not edge_sets[0] & edge_sets[1]
        for b,es in enumerate(edge_sets):
            tree = self.g.minimal_tree(es,list(T))
            assert not tree & self.used
            self.used.update(tree)
            use = {v:[] for v in self.g.V}
            for e in sorted(tree):
                u,v=self.g.edges[e]
                use[u].append(e)
                use[v].append(e)
            for v,ps in T.items():
                use[v].append(ps[b])
            for v,bs in use.items():
                self.equal(v,bs)
        self.stats[reason]+=1

    def wire_path(self,p):
        self.g.validate_path(p)
        if not p.e:
            b=self.temp(p.v[0])
            return b,b
        assert not set(p.e)&self.used
        self.used.update(p.e)
        for i,v in enumerate(p.v[1:-1],1):
            self.equation(v,p.e[i-1],p.e[i])
        return p.e[0],p.e[-1]

    def butterfly(self, arcs, comp, attach, T):
        # arcs in order AB, AC, BC; choose U,V,X from each open arc.
        A,B,C=list(T)
        U,V,X=attach
        AB,AC,BC=arcs
        AU,UB=AB.cut(U)
        AV,VC=AC.cut(V)
        BX,XC=BC.cut(X)
        cV,cE=comp
        tree=self.g.minimal_tree(cE,[U,V,X])
        adj=self.g.adj(cV,tree)
        # Median of the three attachment points, allowed to be an attachment.
        w=[v for v in cV if len(adj[v])==3]
        if w:
            assert len(w)==1
            W=w[0]
        else:
            # Pruned tree with no degree3 is a path: unique attachment interior.
            ws=[v for v in (U,V,X) if len(adj[v])==2]
            assert len(ws)==1
            W=ws[0]
        UW=self.g.bfs_path(cV,tree,U,W)
        VW=self.g.bfs_path(cV,tree,V,W)
        WX=self.g.bfs_path(cV,tree,W,X)
        au_a,au_u=self.wire_path(AU)
        av_a,av_v=self.wire_path(AV)
        ub_u,ub_b=self.wire_path(UB)
        vc_v,vc_c=self.wire_path(VC)
        xb_x,xb_b=self.wire_path(BX.rev())
        xc_x,xc_c=self.wire_path(XC)
        uw_u,uw_w=self.wire_path(UW)
        vw_v,vw_w=self.wire_path(VW)
        wx_w,wx_x=self.wire_path(WX)
        ax,ay=T[A]; bx,by=T[B]; cx,cy=T[C]
        self.equation(A,au_a,ax)
        self.equation(A,av_a,ay)
        self.equal(U,[au_u,ub_u,uw_u])
        self.equal(V,[av_v,vc_v,vw_v])
        self.equation(W,uw_w,vw_w,wx_w)
        self.equal(X,[wx_x,xb_x,xc_x])
        self.equation(B,ub_b,bx)
        self.equation(B,xb_b,bx,by)
        self.equation(C,vc_c,cy)
        self.equation(C,xc_c,cx,cy)
        self.stats["butterfly"]+=1

    def easy_cycle(self,V,E,cyc,T):
        A,B,C=list(T)
        ars=self.g.arcs(cyc,A,B,C)
        AB,AC,BC=ars
        comps=self.g.comps(V,E-set(cyc.e))
        for cv,ce in comps:
            # Includes both-terminal case through closed opposite arc endpoint.
            for term,opposite,other1,other2 in [(A,BC,AB,AC),(B,AC,AB,BC),(C,AB,AC,BC)]:
                if term in cv:
                    hits=cv&set(opposite.v)
                    if hits:
                        p=self.g.bfs_path(cv,ce,term,min(hits))
                        self.two_trees([set(other1.e)|set(other2.e),set(opposite.e)|set(p.e)],T,"terminal-opposite")
                        return True,ars,comps
            intern=[cv&set(a.v[1:-1]) for a in ars]
            if all(intern):
                self.butterfly(ars,(cv,ce),[min(x) for x in intern],T)
                return True,ars,comps
        return False,ars,comps

    def cycle_common(self,V,E,cyc,T):
        done,ars,comps=self.easy_cycle(V,E,cyc,T)
        if done:
            return
        A,B,C=list(T)
        AB,AC,BC=ars
        for a,b,c,p,left,right in [(A,B,C,AB,AC,BC),(A,C,B,AC,AB,BC),(B,C,A,BC,AB,AC)]:
            # left and right are the closed arcs on the a and b sides.
            if self.chain:
                result=self.interval_chain(V,E,cyc,T,p,left,right,comps,a,b,c)
                if result:
                    return
                continue
            HE=set(p.e)
            HV=set(p.v)
            for cv,ce in comps:
                if cv&set(p.v):
                    HE |= ce
                    HV |= cv
            SA={a}|(HV & (set(left.v)-{a,c}))
            SB={b}|(HV & (set(right.v)-{b,c}))
            assert c not in HV and not SA & SB
            paths=self.g.two_anchor_paths(HE,SA,SB,p)
            if paths is None:
                continue
            paths=list(paths)
            for i in range(2):
                qs=paths[i]; qt=paths[1-i]
                if qs.v[0]==a and qt.v[-1]==b:
                    self.two_trees([set(qs.e)|set(right.e),set(qt.e)|set(left.e)],T,"anchor-distinct")
                    return
            P=next(q for q in paths if q.v[0]==a and q.v[-1]==b)
            Q=next(q for q in paths if q is not P)
            assert Q.v[0]!=a and Q.v[-1]!=b
            cross=set(P.v)&set(Q.v)
            if cross:
                v=min(cross)
                ps,pt=P.cut(v)
                qs,qt=Q.cut(v)
                self.two_trees([set(ps.e)|set(qt.e)|set(right.e),set(pt.e)|set(qs.e)|set(left.e)],T,"anchor-cross")
                return
            # No vertex intersection. The proof shows Q meets original AB
            # internally and an unused connector reaches the new cycle.
            assert set(Q.v)&set(p.v[1:-1])
            BtoC=right if right.v[0]==b else right.rev()
            CtoA=left if left.v[0]==c else left.rev()
            new=P.join(BtoC).join(CtoA)
            good,_,_=self.easy_cycle(V,E,new,T)
            assert good, "new cycle must have an easy witness"
            self.stats["anchor-new-cycle"]+=1
            return
        raise ValueError("3-terminal partition bound violated (every arc has a one-edge cut)")

    def interval_chain(self,V,E,cyc,T,p,left,right,comps,a,b,c):
        # Independent alternative constructor for the common-cycle proof.
        ix={v:i for i,v in enumerate(p.v)}
        af=[]; bf=[]; free=[]
        leftside=set(left.v)-{c}
        rightside=set(right.v)-{c}
        for cv,ce in comps:
            h=cv&set(p.v)
            if not h:
                continue
            l,r=min(ix[v] for v in h),max(ix[v] for v in h)
            a_anchor=cv&leftside; b_anchor=cv&rightside
            assert not (a_anchor and b_anchor)
            if a_anchor:
                af.append((r,min(a_anchor),cv,ce))
            elif b_anchor:
                bf.append((l,min(b_anchor),cv,ce))
            elif l<r:
                free.append((l,r,cv,ce))
        assert af and bf
        L,za,av,ae=max(af,key=lambda x:x[0])
        R,zb,bv,be=min(bf,key=lambda x:x[0])
        assert L!=R
        PA=self.g.bfs_path(av,ae,za,p.v[L])
        PB=self.g.bfs_path(bv,be,zb,p.v[R])
        def seg(i,j):
            assert i<=j
            return Path(p.v[i:j+1],p.e[i:j])
        if L>R:
            self.two_trees([set(left.e)|set(PA.e)|set(seg(L,len(p.e)).e),
                            set(right.e)|set(PB.e)|set(seg(0,R).e)],T,"chain-forced")
            return True
        chain=[]
        x=L
        while x<R:
            choices=[q for q in free if q[0]<x<q[1]]
            if not choices:
                # x is not an attachment endpoint of an eligible free component
                # which extends beyond x, because each point is in a unique comp.
                # For the initial x=L, x is forced; later x=r_i belongs to
                # earlier component whose maximum is x, so strict containment
                # misses no candidate covering the next edge.
                return False
            q=max(choices,key=lambda q:q[1])
            l,r,cv,ce=q
            assert not chain or l> (L if len(chain)==1 else chain[-2][1])
            chain.append((l,r,self.g.bfs_path(cv,ce,p.v[l],p.v[r])))
            x=r
        assert x>R and chain
        # alternating routes, with monotone segments between non-adjacent chords
        X=seg(0,0); Y=seg(L,L)
        iX=0; iY=L
        for i,(l,r,q) in enumerate(chain):
            if i%2==0:
                X=X.join(seg(iX,l)).join(q); iX=r
            else:
                Y=Y.join(seg(iY,l)).join(q); iY=r
        if len(chain)%2==0:
            X=X.join(seg(iX,R)); Y=Y.join(seg(iY,len(p.e)))
            self.two_trees([set(X.e)|set(PB.e)|set(right.e),
                            set(Y.e)|set(PA.e)|set(left.e)],T,"chain-even")
        else:
            X=X.join(seg(iX,len(p.e))); Y=Y.join(seg(iY,R))
            assert not set(X.e)&set(Y.e)
            BtoC=right if right.v[0]==b else right.rev()
            CtoA=left if left.v[0]==c else left.rev()
            new=X.join(BtoC).join(CtoA)
            good,_,_=self.easy_cycle(V,E,new,T)
            assert good
            self.stats["chain-odd-new-cycle"]+=1
        return True

    def biconnected(self,V,E,T):
        A,B,C=list(T)
        p,q=self.g.vertex_fan(V,E,A,{B},True)
        cyc=p.join(q.rev())
        if C in cyc.v:
            self.cycle_common(V,E,cyc,T)
            return
        p,q=self.g.vertex_fan(V,E,C,set(cyc.v),False)
        x=p.v[-1]; y=q.v[-1]
        fan=p.rev().join(q)
        r,s=self.g.cycle_paths(cyc,x,y)
        for arc in (r,s):
            if A in arc.v and B in arc.v:
                self.cycle_common(V,E,arc.join(fan.rev()),T)
                return
        arcs=[r,s,fan]
        terminals=[next(iter(set(arc.v[1:-1])&set(T))) for arc in arcs]
        assert set(terminals)==set(T)
        ts=[set(),set()]
        for arc,t in zip(arcs,terminals):
            l,r=arc.cut(t)
            ts[0].update(l.e); ts[1].update(r.e)
        self.two_trees(ts,T,"theta")

    def solve(self,V,E,T):
        # All distinct physical positions in this recursive component.
        if len(T)==1:
            self.stats["one-site"]+=1
            return
        if len(T)==2:
            a,b=list(T)
            paths=self.g.two_anchor_paths(E,{a},{b})
            if paths is None:
                raise ValueError("two-terminal cut bound violated")
            self.two_trees([set(p.e) for p in paths],T,"pair")
            return
        assert len(T)==3
        # Reduce at an articulation vertex. Local 2/3-partition lower bounds
        # inherit by extending the color of the cut vertex to omitted pieces.
        for v in sorted(V):
            E0={e for e in E if v not in self.g.edges[e]}
            pieces=self.g.comps(V-{v},E0)
            if len(pieces)<=1:
                continue
            self.stats["articulation"]+=1
            chosen=[(cv,ce) for cv,ce in pieces if cv&set(T)]
            if len(chosen)==1:
                cv,ce=chosen[0]
                W=cv|{v}
                return self.solve(W,{e for e in E if set(self.g.edges[e])<=W},T)
            pv=T.get(v)
            if pv is None:
                pv=(self.temp(v),self.temp(v))
            for cv,ce in chosen:
                W=cv|{v}
                TT={x:bs for x,bs in T.items() if x in W}
                TT[v]=pv
                self.solve(W,{e for e in E if set(self.g.edges[e])<=W},TT)
            return
        self.biconnected(V,E,T)

    def finish(self):
        g=self.g
        T={}
        for i,v in enumerate(g.terminals):
            ps=(self.m+2*i,self.m+2*i+1)
            if v in T:
                self.equation(v,ps[0],T[v][0])
                self.equation(v,ps[1],T[v][1])
            else:
                T[v]=ps
        c=next((z for z in g.comps(g.V,g.E) if set(T)<=z[0]),None)
        if c is None:
            raise ValueError("terminals disconnected")
        self.solve(*c,T)
        return self.finalize()

    def finalize(self):
        g=self.g
        # Unused binary wires have one fixed label, including loops.
        for e,(u,v) in enumerate(g.edges):
            if e not in self.used:
                self.equation(u,e)
        # Eliminate temporary label variables LOCALLY, one XOR pivot each.
        # This constructs actual indicator tables on the original ports.
        # The removed variable is uniquely determined by the pivot equation.
        for k in range(self.m+6,self.nvars):
            v=next(iter(self.loc[k]))
            basis=self.eq[v]
            row=next((x for x in basis if x>>k&1),None)
            assert row is not None
            basis.remove(row)
            self.eq[v]=[x^row if x>>k&1 else x for x in basis]
            self.eq[v]=[x for x in self.eq[v] if x]
        assert verify(g,self.eq)
        return self.eq

def rank_basis(rows):
    piv={}
    for row in rows:
        while row:
            i=row.bit_length()-1
            if i in piv:
                row ^= piv[i]
            else:
                piv[i]=row
                break
    return piv

def in_span(row,piv):
    while row:
        i=row.bit_length()-1
        if i not in piv:
            return False
        row ^= piv[i]
    return True

def verify(g,eq):
    """Independent linear-algebra check of the actual local indicator tables."""
    m=len(g.edges)
    loc=[set(e) for e in g.edges]+[{v} for v in g.terminals for _ in range(2)]
    rows=[]
    for v,ls in eq.items():
        if v not in g.V:
            return False
        for row in ls:
            if row<0 or row>>(m+6):
                return False
            for i in range(m+6):
                if row>>i&1 and v not in loc[i]:
                    return False
            rows.append(row)
    piv=rank_basis(rows)
    # Exactly two free bits. No hidden/internal free label at fixed terminals.
    if len(piv)!=m+4 or len(rank_basis(x&((1<<m)-1) for x in rows))!=m:
        return False
    # Every solution's physical word lies in the two-dimensional diagonal.
    # Since projection is injective on a two-dimensional solution space,
    # all four equal words are realized, with unique internal label.
    return all(in_span((1<<(m+b))^(1<<(m+2*j+b)),piv) for j in (1,2) for b in (0,1))

def cut_conditions(g):
    """Small-graph test oracle, independent of constructor."""
    n=len(g.V); T=set(g.terminals); A=g.terminals[0]
    for rest in product(range(2),repeat=n-1):
        col=list(rest); col.insert(A,0)
        if len({col[v] for v in T})<2:
            continue
        if sum(col[u]!=col[v] for u,v in g.edges)<2:
            return False
    if len(T)==3:
        free=sorted(g.V-T)
        for col_free in product(range(3),repeat=len(free)):
            col=dict(zip(g.terminals,range(3)))
            col.update(zip(free,col_free))
            if sum(col[u]!=col[v] for u,v in g.edges)<4:
                return False
    return True

def chain_fixture(k):
    # Known terminal cycle with forced A/B placements and a free interval chain.
    assert k>=1
    A,B,C=0,1,2
    L,R,za,zb=3,4,5,6
    l=[7+2*i for i in range(k)]; r=[8+2*i for i in range(k)]
    ab=[A,l[0],L]
    for i in range(1,k):
        ab.extend([l[i],r[i-1]])
    ab.extend([R,r[-1],B])
    cycle=ab+[zb,C,za,A]
    edges=list(zip(cycle,cycle[1:]))+[(L,za),(R,zb)]+list(zip(l,r))
    g=Graph(7+2*k,edges,[A,B,C])
    p=Path(cycle,range(len(cycle)-1))
    return g,p

def self_test(max_n):
    stats=[Counter(),Counter()]
    cases=good=bad=0
    for n in range(3,max_n+1):
        all_edges=list(combinations(range(n),2))
        for mask in range(1<<len(all_edges)):
            E=[e for i,e in enumerate(all_edges) if mask>>i&1]
            g=Graph(n,E,[0,1,2])
            expected=cut_conditions(g)
            cases+=1
            good+=expected
            bad+=not expected
            for i in (0,1):
                obj=Constructor(g,chain=bool(i))
                try:
                    eq=obj.finish()
                except ValueError:
                    assert not expected,(n,E,i)
                    continue
                assert expected,(n,E,i)
                assert verify(g,eq)
                stats[i].update(obj.stats)
        print("n",n,"cumulative graphs",cases,"feasible",good, flush=True)
    for k in range(1,13):
        g,p=chain_fixture(k)
        # Force exercise of specified common cycle for both constructions.
        T={v:(len(g.edges)+2*i,len(g.edges)+2*i+1) for i,v in enumerate(g.terminals)}
        for i in (0,1):
            obj=Constructor(g,chain=bool(i))
            obj.cycle_common(g.V,g.E,p,T)
            eq=obj.finalize()
            assert verify(g,eq)
            stats[i].update(obj.stats)
    # Additional exact parallel-edge, bridge, loop and repeated-terminal cases.
    special=[
        Graph(3,[(0,1),(0,1),(1,2),(1,2)],[0,1,2]),
        Graph(4,[(0,3),(0,3),(1,3),(1,3),(2,3),(2,3)],[0,1,2]),
        Graph(4,[(0,3),(0,3),(1,3),(1,3),(2,3),(2,3),(0,0)],[1,0,1]),
        Graph(4,[(0,0),(1,2)],[0,0,0]),
        Graph(4,[(0,1),(0,1),(1,2),(1,2),(2,3)],[0,1,2]),
        Graph(3,[(0,1),(1,2)],[0,1,2]),
        Graph(4,[(0,1),(0,1),(2,3),(2,3)],[0,1,2]),
        Graph(7,[(0,3),(0,4),(1,3),(1,6),(2,4),(2,6),
                 (3,5),(4,5),(5,6)],[0,1,2])
    ]
    for g in special:
        expected=cut_conditions(g)
        for i in (0,1):
            obj=Constructor(g,chain=bool(i))
            try:
                eq=obj.finish()
            except ValueError:
                assert not expected
                continue
            assert expected and verify(g,eq)
            stats[i].update(obj.stats)
    print("checked labeled simple graphs",cases,"feasible",good,"infeasible",bad)
    print("both algorithms verified every result; 12 interval-chain fixtures and",len(special),"parallel/repeated-terminal/other fixtures")
    print("flow proof branch counts",dict(stats[0]))
    print("chain proof branch counts",dict(stats[1]))

def main():
    ap=argparse.ArgumentParser(__doc__)
    ap.add_argument("--small",type=int,default=None,help="exhaustive small-graph test n=3..N (N<=6 recommended)")
    ap.add_argument("--input",help="JSON file with n, edges, terminals")
    ap.add_argument("--chain",action="store_true",help="alternative interval-chain algorithm")
    ap.add_argument("--verify",help="JSON certificate output from --input; validate independently")
    args=ap.parse_args()
    if args.verify:
        x=json.load(open(args.verify))
        g=Graph(x["n"],x["edges"],x["terminals"])
        eq={int(v):rs for v,rs in x["equations"].items()}
        assert verify(g,eq)
        print("certificate valid (local support, dimension2, unique internal labels, physical diagonal)")
    elif args.input:
        x=json.load(open(args.input))
        g=Graph(x["n"],x["edges"],x["terminals"])
        obj=Constructor(g,chain=args.chain)
        try:
            eq=obj.finish()
        except ValueError as err:
            print(json.dumps({"feasible":False,"reason":str(err)}))
            return
        print(json.dumps({"n":x["n"],"edges":x["edges"],"terminals":x["terminals"],
                          "feasible":True,"equations":eq,"construction":dict(obj.stats)},indent=2))
    else:
        self_test(args.small if args.small is not None else 5)

if __name__=="__main__":
    main()
