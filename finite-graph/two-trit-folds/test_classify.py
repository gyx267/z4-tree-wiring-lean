#!/usr/bin/env python3
"""AI-developed independent checks of the decision procedure and its witnesses."""
from collections import Counter
from itertools import combinations, product
import json
from math import prod
from pathlib import Path
from random import Random

from classify import classify

HERE=Path(__file__).resolve().parent
TARGET={frozenset(e):n for e,n in zip(('AX','AY','XY','BC','XB','YC'),(2,2,2,2,3,3))}


def minimum(vertices,marks,edges,binary=False):
    """Literal colorings for small graphs. No deletion procedure is used."""
    vertices=sorted(vertices)
    free=[u for u in vertices if u not in marks]
    chosen=[(u,v,min(d,4) if d!=3 else 2) if binary else (u,v,d)
            for u,v,d in edges if u in vertices and v in vertices and u!=v and d>1]
    best=[None, None]
    for k,starts in [(2,[(0,1,0),(0,0,1),(0,1,1)]),(3,[(0,1,2)])]:
        for init in starts:
            head=dict(zip(marks,init))
            if tuple(head[t] for t in marks)!=init:
                continue
            for more in product(range(k),repeat=len(free)):
                col=head|dict(zip(free,more))
                score=prod(d for u,v,d in chosen if col[u]!=col[v])
                if best[k-2] is None or best[k-2]>score:
                    best[k-2]=score
    return [10**6 if x is None else x for x in best]


def good(vertices,marks,edges,binary=False):
    a,b=minimum(vertices,marks,edges,binary)
    return a>=4 and b>=16


def route(role,info,ports,labels,marks,edges):
    m,p,q=info['mark'],info['trit_port'],info['bit_port']
    assert m in marks and labels[m]==role
    assert p==ports[role,'U'][0] and q==ports[role,'V' if role=='W' else 'W'][0]
    used=set()
    sets=[]
    for name,start in [('x',m),('y',m),('branch',q)]:
        seen={start}
        current=start
        for u,i,j,v in info[name]:
            a,b,d=edges[i]
            assert current==u and {a,b}=={u,v} and v not in seen
            assert labels[u]==labels[v]==role and d!=3
            assert 0<=j<(2 if d>=4 else 1 if d==2 else 0)
            assert (i,j) not in used
            used.add((i,j))
            seen.add(v)
            current=v
        if name=='branch':
            assert current in sets[0]
            assert (seen-{current}).isdisjoint(sets[0]|sets[1])
        else:
            assert current==p
        sets.append(seen)


def check(n,marks,edges,expected=None,literal=True):
    r=classify(n,marks,edges)
    if expected is not None:
        assert r['fits']==expected
    if literal:
        ok=good(range(n),marks,edges)
        easy=good(range(n),marks,edges,True)
        assert (r['by'] in ('two','three'))==(not ok)
        assert (r['by']=='binary')==easy
    if r['by'] in ('two','three'):
        k=2 if r['by']=='two' else 3
        c=r['cut']
        assert {c[m] for m in marks}==set(range(k))
        assert prod(d for u,v,d in edges if c[u]!=c[v])==r['product']<(4 if k==2 else 16)
        assert not r['fits']
    elif r['by']=='fold':
        f=r['image']
        assert {f[m] for m in marks}==set('ABC') and set(f)==set('ABCXY')
        actual={}
        for u,v,d in edges:
            if d==1 or f[u]==f[v]:
                continue
            pair=frozenset((f[u],f[v]))
            actual[pair]=actual.get(pair,1)*d
        assert actual==TARGET and not r['fits']
    elif r['by']=='blocks':
        assert r['fits']
        labels=r['roles']
        assert {labels[m] for m in marks}==set('UVW')
        ports={}
        for u,v,d in edges:
            i,j=labels[u],labels[v]
            if d>1 and i!=j:
                assert (i,j) not in ports and d==(3 if 'U' in (i,j) else 2)
                ports[i,j]=(u,d)
                ports[j,i]=(v,d)
        assert len(ports)==6
        center=[u for u in range(n) if labels[u]=='U']
        a,p,q=r['center']
        assert a in marks and a in center and (p,q)==(ports['U','V'][0],ports['U','W'][0])
        assert good(center,[a,p,q],edges,True)
        route('V',r['left'],ports,labels,marks,edges)
        route('W',r['right'],ports,labels,marks,edges)
    else:
        assert r=={'fits':True,'by':'binary'}
    return r


def tables(n,edges,words):
    """Direct integer contraction, fixing only allowed rows, on larger examples."""
    assert len(words)==len(edges)
    assert all(max(map(int,w))<d for w,(_,_,d) in zip(words,edges))
    indices=[[k for k,(u,v,d) in enumerate(edges) if i in (u,v)] for i in range(n)]
    masks=[{(l if v<3 else -1, tuple(words[k][l] for k in indices[v])) for l in range(4)}
           for v in range(n)]
    got=Counter()
    def extend(todo,f,phys):
        if not todo:
            assert len(f)==len(edges)
            got[tuple(phys[i] for i in range(3))]+=1
            return
        u=max(todo,key=lambda v:(sum(e in f for e in indices[v]),-v))
        for letter,row in masks[u]:
            partial=dict(zip(indices[u],row))
            if all(f.get(i,x)==x for i,x in partial.items()):
                extend(todo-{u},f|partial,phys|{u:letter})
    extend(set(range(n)),{}, {})
    assert got==Counter({(a,a,a):1 for a in range(4)})
    print(f'{n} vertices, {len(edges)} edges: all 64 physical entries verified, one witness per letter.')


def larger():
    sample=json.loads((HERE/'parity.json').read_text())
    edges=sample['edges']
    r=check(**sample,expected=True)
    assert r['by']=='blocks' and r['center']==[0,3,4]
    # Test whether two edge-disjoint supports can serve the three center positions.
    def spans(mask):
        seen={0}
        for _ in range(7):
            for k,(u,v,_) in enumerate(edges[:9]):
                if (mask>>k)&1 and (u in seen or v in seen):
                    seen.update((u,v))
        return {0,3,4}<=seen
    assert not any(spans(m) and spans(511-m) for m in range(512))
    print('9-vertex center: none of 512 complementary assignments spans twice.')
    x,y,z,s,t='0011','0101','0110','0112','1021'
    center=[x]*3+[y]*3+[z]*3
    tables(9,edges,center+[s,t,x])
    # Extend the two outer blocks. One uses a branch off a path, the other
    # has both lanes of a width-seven edge. Include a loop and a unit wire.
    ext=edges[:9]+[[1,10,2],[10,9,2],[1,11,2],[11,9,2],[10,12,2],
                   [2,13,7],[13,14,2],[3,9,3],[4,13,3],[12,14,2],[2,2,2],[0,14,1]]
    ans=check(15,[0,1,2],ext,True,literal=False)
    assert ans['by']=='blocks' and any(s['branch'] for s in (ans['left'],ans['right']))
    tables(15,ext,center+[x,x,y,y,x,'0123',x,s,t,x,'0000','0000'])
    print('15-vertex routes, higher width, loop and unit wire checked without brute-force global cuts.')
    # Subdivide the BC edge of C. Add helpers attached through parallel and high widths.
    neg=[(0,3,2),(0,4,2),(3,4,2),(1,5,2),(5,2,2),(3,1,3),(4,2,3),
         (1,6,2),(1,6,2),(6,7,5),(3,3,2)]
    assert check(8,[0,1,2],neg,False)['by']=='fold'
    print('8-vertex subdivided obstruction checked, including parallel edges.')


def all_labels():
    # Recheck every input order obtained by independently permuting the three
    # terminals and three helper labels. Avoid a second invocation for a stabilizer.
    from itertools import permutations
    keys=list(combinations(range(6),2))
    transforms=[[keys.index(tuple(sorted((p[u],p[v])))) for u,v in keys]
                for m in permutations(range(3)) for h in permutations(range(3,6))
                for p in [m+h]]
    totals=Counter()
    with (HERE/'six.tsv').open(encoding='ascii') as rows:
        next(rows)
        for row in rows:
            word,n,kind,_=row.rstrip().split('\t')
            words={tuple(int(word[i]) for i in tf) for tf in transforms}
            assert len(words)==int(n)
            for widths in sorted(words):
                edges=[(u,v,d) for (u,v),d in zip(keys,widths) if d!=1]
                if sum((i+1)*d for i,d in enumerate(widths))%2:
                    edges=[(v,u,d) for u,v,d in reversed(edges)]
                out=check(6,[0,1,2],edges,kind!='fold',literal=False)
                totals[out['by']]+=1
    assert totals=={'blocks':115641,'fold':540}
    print('All critical labelings with varied edge order:',dict(sorted(totals.items())))


def main():
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--all-labelings',action='store_true')
    args=ap.parse_args()
    pairs=list(combinations(range(6),2))
    counts=Counter()
    with (HERE/'six.tsv').open(encoding='ascii') as rows:
        next(rows)
        for line in rows:
            w,n,k,_=line.rstrip().split('\t')
            edges=[(a,b,int(d)) for (a,b),d in zip(pairs,w)]
            r=check(6,[0,1,2],edges,k!='fold')
            counts[r['by']]+=1
    assert counts=={'blocks':3738,'fold':18}
    print('All critical six-vertex representatives:',dict(sorted(counts.items())))
    if args.all_labelings:
        all_labels()
    larger()
    # Explicit rerouting test. A BFS starting with 0-1-2-3 must cancel 1-2.
    # The two avoiding arms are 0-4-5-2 and 1-6-7-3.
    from classify import graph,outer
    graph_edges=[(u,v,2) for u,v in [(0,1),(1,2),(2,3),(0,4),(4,5),(5,2),(1,6),(6,7),(7,3)]]
    paths=outer(graph(range(8),graph_edges),0,3,6)
    assert len(paths['x'])==len(paths['y'])==4 and not paths['branch']
    assert not any(e==1 for k in ('x','y') for _,e,_,_ in paths[k])
    print('Residual rerouting: cancellation and two four-edge paths verified.')
    rng=Random(5729)
    extras=Counter()
    for i in range(480):
        n=rng.randint(3,8)
        marks=rng.sample(range(n),3)
        edges=[(rng.randrange(n),rng.randrange(n),rng.choice([1,2,2,2,4,5,9]))
               for _ in range(rng.randint(0,3*n))]
        edges.extend((rng.randrange(n),rng.randrange(n),3) for _ in range(i%3))
        rng.shuffle(edges)
        extras[check(n,marks,edges)['by']]+=1
    print('480 seeded small multigraphs, literal partition comparison:',dict(sorted(extras.items())))
    for n,m,e in [(2,[0,1,2],[]),(3,[0,1,1],[]),(3,[0,1,2],[(0,1,0)]),
                  (3,[0,1,2],[(0,1,3)]*3),(3,[0,1,2],[(0,3,4)])]:
        try:
            classify(n,m,e)
        except ValueError:
            continue
        raise AssertionError('bad instance accepted')
    print('PASS. Five out-of-domain inputs rejected.')


if __name__=='__main__':
    main()
