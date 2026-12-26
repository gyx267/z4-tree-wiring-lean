"""Exact finite checks for weighted graph metric and block reduction only."""
from itertools import combinations, combinations_with_replacement

def blocks(n, edges):
    adj=[[] for _ in range(n)]
    for j,(a,b,w) in enumerate(edges):
        adj[a].append((b,j)); adj[b].append((a,j))
    discovery=[-1]*n; stack=[]; out=[]; tick=0
    def dfs(u,parent):
        nonlocal tick
        discovery[u]=low=tick; tick+=1
        for v,e in adj[u]:
            if e==parent: continue
            if discovery[v] < 0:
                stack.append(e); lv=dfs(v,e); low=min(low,lv)
                if lv>=discovery[u]:
                    c=[]
                    while True:
                        f=stack.pop(); c.append(f)
                        if f==e: break
                    out.append(c)
            elif discovery[v]<discovery[u]:
                stack.append(e); low=min(low,discovery[v])
        return low
    dfs(0,-1)
    return out if tick==n else None

def distance(n,edges):
    inf=10**8
    d=[[0 if i==j else inf for j in range(n)] for i in range(n)]
    for u,v,w in edges:
        d[u][v]=d[v][u]=min(d[u][v],w)
    for k in range(n):
        for i in range(n):
            for j in range(n):
                d[i][j]=min(d[i][j],d[i][k]+d[k][j])
    return d

def tree_path(adj,a,b):
    parent={a:None}; q=[a]
    for v in q:
        if v==b: break
        for u in adj[v]:
            if u not in parent: parent[u]=v; q.append(u)
    assert b in parent
    path=[b]
    while path[-1]!=a: path.append(parent[path[-1]])
    return path[::-1]

def cycle_arcs(edges,ids,a,b,c):
    adj={}
    for j in ids:
        u,v,w=edges[j]
        adj.setdefault(u,[]).append((v,w)); adj.setdefault(v,[]).append((u,w))
    assert all(len(nei)==2 for nei in adj.values())
    seq=[]; start=a; prev=None; u=a; length=0
    while True:
        v,w=next((v,w) for v,w in adj[u] if v!=prev)
        length+=w; prev,u=u,v
        if u in (a,b,c): seq.append(length); length=0
        if u==start: break
    assert len(seq)==3 and sum(seq)==sum(edges[j][2] for j in ids)
    return sorted(seq)

def check_graph(n,edges,bs):
    adj=[[] for _ in range(n+len(bs))]
    vs=[]; is_cactus=True
    for i,bb in enumerate(bs):
        vertices={v for j in bb for v in edges[j][:2]}; vs.append(vertices)
        for v in vertices:
            adj[v].append(n+i); adj[n+i].append(v)
        degree={v:0 for v in vertices}
        for j in bb:
            u,v,w=edges[j]; degree[u]+=1; degree[v]+=1
        if len(bb)!=1 and not all(k==2 for k in degree.values()): is_cactus=False
    assert sum(len(x) for x in adj)==2*(len(adj)-1)
    # Connected incidence graph plus edge count certifies tree.
    reached={0}; q=[0]
    for v in q:
        for u in adj[v]:
            if u not in reached: reached.add(u); q.append(u)
    assert len(reached)==len(adj)
    ds=distance(n,edges)
    paths={(a,b):tree_path(adj,a,b) for a in range(n) for b in range(len(adj))}
    central_d=[distance(n,[edges[j] for j in bb]) for bb in bs]
    triples=cuts=strict=repeat=0
    for a,b,c in combinations_with_replacement(range(n),3):
        m=set(paths[a,b])&set(paths[a,c])&set(paths[b,c]); assert len(m)==1
        m=m.pop(); t=(a,b,c); triples+=1; repeat+=len(set(t))<3
        P=ds[a][b]+ds[a][c]+ds[b][c]
        s=min(sum(ds[x][v] for x in t) for v in range(n))
        if m<n:
            arm=sum(ds[x][m] for x in t)
            assert P==2*arm and s==arm
        else:
            i=m-n; at=tuple(paths[x,m][-2] for x in t)
            assert len(set(at))==3 and all(v in vs[i] for v in at)
            arm=sum(ds[x][v] for x,v in zip(t,at))
            d=central_d[i]; A,B,C=at
            Pc=d[A][B]+d[A][C]+d[B][C]
            sc=min(sum(d[x][v] for x in at) for v in vs[i])
            assert P==2*arm+Pc and s==arm+sc
            if is_cactus:
                assert len(bs[i])>1
                x,y,z=cycle_arcs(edges,bs[i],*at)
                assert Pc==x+y+min(z,x+y) and sc==x+y
                assert (2*s>P)==(z<x+y)
                strict+=2*s>P
        # Doubled real-distance tent heights, exact even at odd perimeters.
        rad=[ds[t[i]][t[(i+1)%3]]+ds[t[i]][t[(i+2)%3]]-ds[t[(i+1)%3]][t[(i+2)%3]] for i in range(3)]
        assert min(rad)>=0 and sum(rad)==P
        f=[[max(rad[i]-2*ds[t[i]][v],0) for v in range(n)] for i in range(3)]
        for v in range(n):
            assert sum(g[v]>0 for g in f)<=1
        for u,v,w in edges:
            assert sum(abs(g[u]-g[v]) for g in f)<=2*w
            cuts+=1
    return triples,cuts,repeat,strict,is_cactus

counts=[0,0,0,0,0,0]
# Every connected labeled graph through five vertices. Six-vertex graphs:
# all connected cacti (and a deterministic subset of non-cacti).
for n in range(1,7):
    universe=list(combinations(range(n),2))
    for mask in range(1<<len(universe)):
        edges=[(u,v,(mask+13*j+3*u+v)%5) for j,(u,v) in enumerate(universe) if mask>>j&1]
        bs=blocks(n,edges)
        if bs is None: continue
        is_cactus=all(len(bb)==1 or len(bb)==len({v for j in bb for v in edges[j][:2]}) for bb in bs)
        if n==6 and not is_cactus and mask%101: continue
        triples,cuts,repeat,strict,cac=check_graph(n,edges,bs)
        assert cac==is_cactus
        counts[0]+=1; counts[1]+=triples; counts[2]+=cuts; counts[3]+=repeat; counts[4]+=strict; counts[5]+=cac
    print("up to n =",n,counts,flush=True)
print("PASS: graphs, triples, edge loads, repeated-site triples, strict cactus triples, cacti =",counts)
