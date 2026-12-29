#!/usr/bin/env python3
"""AI-developed decision procedure for the two-trit theorem, Python 3.10+.

Input JSON has n, marks and edges. Vertices and edge positions are zero-based.
A path consists of [from, edge index, lane index, to] steps. The bit branch
is listed from its port toward the main path. A positive binary claim uses
the earlier binary theorem; this is not an exhaustive tensor-table synthesizer.
"""
import argparse
from collections import deque
from itertools import combinations
import json
from math import prod
from pathlib import Path


def validate(n, marks, edges):
    if type(n) is not int or n < 3:
        raise ValueError('n must be an integer at least three')
    def vertex(v):
        return type(v) is int and 0 <= v < n
    if len(marks)!=3 or not all(map(vertex,marks)) or len(set(marks))!=3:
        raise ValueError('three distinct marked vertices required')
    for u,v,d in edges:
        if not vertex(u) or not vertex(v) or type(d) is not int or d<1:
            raise ValueError('each edge needs two valid endpoints and a positive integer width')
    if sum(d==3 for _,_,d in edges)>2:
        raise ValueError('this theorem allows at most two dimension-three edges')


def graph(vertices, edges):
    adj={u:[] for u in vertices}
    for i,(u,v,d) in enumerate(edges):
        if u==v or u not in adj or v not in adj:
            continue
        for j in range(0 if d==1 else 1 if d<=3 else 2):
            adj[u].append((v,(i,j)))
            adj[v].append((u,(i,j)))
    return adj


def components(adj, removed):
    result={}
    for start in adj:
        if start in result:
            continue
        stack=[start]
        result[start]=start
        while stack:
            u=stack.pop()
            for v,key in adj[u]:
                if key not in removed and v not in result:
                    result[v]=start
                    stack.append(v)
    return result


def small_cuts(adj,marks,edges):
    """Only ports of capacity one can cross a separating triple after the two-cut test."""
    singles=[key for u in adj for v,key in adj[u] if u<v and edges[key[0]][2]<4]
    for key in [None]+singles:
        ids=components(adj,() if key is None else (key,))
        first=ids[marks[0]]
        if any(ids[m]!=first for m in marks):
            return 'two',{u:int(c!=first) for u,c in ids.items()}
    if len(set(marks))!=3:
        return 'binary',None
    found=None
    for triple in combinations(singles,3):
        ids=components(adj,triple)
        colors={ids[m]:j for j,m in enumerate(marks)}
        if len(colors)<3:
            continue
        # If any deleted lane stayed internal, fewer than three would cross.
        if prod(edges[k][2] for k,_ in triple)<16:
            return 'three',{u:colors.get(c,0) for u,c in ids.items()}
        if found is None:
            found={u:colors.get(c,0) for u,c in ids.items()}
    return ('critical',found) if found is not None else ('binary',None)


def path(adj,start,goals,allowed):
    """Breadth-first path to the first reached goal. Self paths have zero edges."""
    queue=deque([start])
    prev={start:None}
    while queue:
        u=queue.popleft()
        if u in goals:
            steps=[]
            v=u
            while v!=start:
                z,(e,j)=prev[v]
                steps.append([z,e,j,v])
                v=z
            return u,list(reversed(steps))
        for v,key in adj[u]:
            if v not in prev and allowed(u,v,key):
                queue.append(v)
                prev[v]=(u,key)
    raise ArithmeticError('route missing despite the proven cut condition')


def outer(adj,mark,p,q):
    flow={}
    for _ in range(2):
        _,steps=path(adj,mark,{p},lambda u,v,key:flow.get(key)!=(u,v))
        for u,e,j,v in steps:
            key=(e,j)
            if key in flow:
                del flow[key]
            else:
                flow[key]=(u,v)
    paths=[]
    for _ in range(2):
        _,steps=path(adj,mark,{p},lambda u,v,key:flow.get(key)==(u,v))
        paths.append(steps)
        for u,e,j,v in steps:
            del flow[e,j]
    on=[{mark}|{v for _,_,_,v in steps} for steps in paths]
    join,branch=path(adj,q,on[0]|on[1],lambda u,v,key:True)
    if join not in on[0]:
        paths.reverse()
    return dict(mark=mark,trit_port=p,bit_port=q,x=paths[0],y=paths[1],branch=branch)


def classify(n,marks,edges):
    validate(n,marks,edges)
    kind,col=small_cuts(graph(range(n),edges),marks,edges)
    if kind=='binary':
        return dict(fits=True,by='binary')
    if kind!='critical':
        return dict(fits=False,by=kind,cut=[col[i] for i in range(n)],
                    product=prod(d for u,v,d in edges if col[u]!=col[v]))
    ports={}
    for u,v,d in edges:
        if d>1 and col[u]!=col[v]:
            ports[col[u],col[v]]=(u,d)
            ports[col[v],col[u]]=(v,d)
    a,=[x for x in range(3) if all(d==3 for (u,v),(_,d) in ports.items() if u==x)]
    b,c=[x for x in range(3) if x!=a]
    order=a,b,c
    def region(i):
        return graph((v for v in col if col[v]==i),edges)
    center=(marks[a],ports[a,b][0],ports[a,c][0])
    inner,sub=small_cuts(region(a),center,edges)
    if inner=='three':
        fold=''.join('AXY'[sub[u]] if col[u]==a else 'B' if col[u]==b else 'C'
                     for u in range(n))
        return dict(fits=False,by='fold',image=fold)
    if inner!='binary':
        raise ArithmeticError('unexpected internal cut')
    return dict(fits=True,by='blocks',roles=''.join('UVW'[order.index(col[u])]
                for u in range(n)),center=list(center),
                left=outer(region(b),marks[b],ports[b,a][0],ports[b,c][0]),
                right=outer(region(c),marks[c],ports[c,a][0],ports[c,b][0]))


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input',type=Path,help='JSON file with n, marks, edges')
    obj=json.loads(ap.parse_args().input.read_text(encoding='utf-8'))
    print(json.dumps(classify(**obj),ensure_ascii=False,indent=2))
