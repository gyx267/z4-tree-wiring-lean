#!/usr/bin/env python3
"""AI-developed six-vertex certificate generator. Python 3.10+, standard library.

Reconstruct the critical slice from (3,3,2) cuts, independently compare to the
all-profile C++ enumeration if supplied, and emit one record per symmetry orbit.
The companion verify.py needs no code from this file.
"""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path

V = tuple(range(6))
E = tuple(combinations(V,2))
GROUP = [a+b for a in permutations(V[:3]) for b in permutations(V[3:])]
ACTIONS = [tuple(E.index(tuple(sorted((p[u],p[v])))) for u,v in E) for p in GROUP]
B = [c for c in product(range(2),repeat=6) if c[0]==0 and any(c[1:3])]
T = [(0,1,2)+p for p in product(range(3),repeat=3)]
def cross(c):
    return tuple(i for i,(u,v) in enumerate(E) if c[u]!=c[v])
TESTS = [(cross(c),4) for c in B] + [(cross(c),16) for c in T]

def critical():
    seen=set()
    attempts=0
    for c in T:
        # Order of interfaces is 01, 02, 12 before choosing a central block.
        links=[[i for i,(u,v) in enumerate(E) if {c[u],c[v]}=={x,y}]
               for x,y in combinations(range(3),2)]
        internal=[i for i,(u,v) in enumerate(E) if c[u]==c[v]]
        for ports in product(*links):
            for bit in ports:
                d=[1]*15
                for e in ports:
                    d[e]=2 if e==bit else 3
                for xs in product((1,2,4), repeat=len(internal)):
                    attempts+=1
                    for e,x in zip(internal,xs):
                        d[e]=x
                    seen.add(bytes(d))
    good={d for d in seen if all(prod(d[i] for i in cut)>=need for cut,need in TESTS)}
    print("Generated (3,3,2) placements:",attempts,"distinct:",len(seen),"pass:",len(good))
    return good

def orbits(good):
    left=good.copy()
    groups={}
    while left:
        d=left.pop()
        orbit={bytes(d[i] for i in p) for p in ACTIONS}
        assert orbit<=good
        left.difference_update(orbit)
        groups[min(orbit)]=len(orbit)
    assert sum(groups.values())==len(good)
    return dict(sorted(groups.items()))

def profile(d):
    return ''.join(str(x) for x in d)

def block(d,c,b):
    vertices=tuple(v for v in V if c[v]==b)
    lanes=tuple((e,j) for e,(u,v) in enumerate(E) if c[u]==c[v]==b
                for j in range({1:0,2:1,4:2}[d[e]]))
    return vertices,lanes

def port(c,e,b):
    return next(v for v in E[e] if c[v]==b)

def interface(c,d):
    tri=[e for e in cross(c) if d[e]==3]
    bit,=[e for e in cross(c) if d[e]==2]
    b0,b1=sorted(c[v] for v in E[bit])
    a,=set(range(3))-{b0,b1}
    edges=[next(e for e in tri if any(c[v]==b for v in E[e])) for b in (b0,b1)]
    return a,b0,b1,edges[0],edges[1],bit

def central_test(vertices,lanes,marks):
    if len(set(marks))<3:
        return None
    free=tuple(v for v in vertices if v not in marks)
    for colors in product('AXY',repeat=len(free)):
        w=dict(zip(marks+free,'AXY'+''.join(colors)))
        if sum(w[E[e][0]]!=w[E[e][1]] for e,j in lanes)<4:
            return w
    return None

def reach(initial,edges):
    s=set(initial)
    for _ in V:
        for e,j in edges:
            u,v=E[e]
            if u in s or v in s:
                s.update((u,v))
    return s

def trees(marks,lanes,n):
    """Minimal lane sets joining marks, in a fixed deterministic order."""
    for k in range(len(set(marks))-1,n):
        for subset in combinations(lanes,k):
            if set(marks)<=reach(marks[:1],subset):
                if all(not set(marks)<=reach(marks[:1],subset[:i]+subset[i+1:])
                       for i in range(k)):
                    yield subset

def connect(a,p,lanes,n):
    for x in trees((a,p),lanes,n):
        rest=[e for e in lanes if e not in x]
        y=next(trees((a,p),rest,n),None)
        if y is not None:
            return x,y
    raise AssertionError(('two paths missing',a,p,lanes))

X,Y,Z = '0011','0101','0110'
def middle(vertices,lanes,marks):
    for s in trees(marks,lanes,len(vertices)):
        left=tuple(e for e in lanes if e not in s)
        t=next(trees(marks,left,len(vertices)),None)
        if t is not None:
            return ((X,s),(Y,t)),'pair'
    for w in vertices:
        a,p,q=marks
        for s in trees((a,p,w),lanes,len(vertices)):
            left=tuple(e for e in lanes if e not in s)
            for t in trees((a,q,w),left,len(vertices)):
                remain=tuple(e for e in left if e not in t)
                h=next(trees((p,q,w),remain,len(vertices)),None)
                if h is not None:
                    return ((X,s),(Y,t),(Z,h)),'parity'
    raise AssertionError(('central witness missing',vertices,lanes,marks))

def side(vertices,lanes,b,p,q):
    s,t=connect(b,p,lanes,len(vertices))
    on_s=reach([b],s)
    on_t=reach([b],t)
    remaining=tuple(e for e in lanes if e not in s and e not in t)
    for goal in sorted(on_s|on_t):
        h=next(trees((q,goal),remaining,len(vertices)),None)
        if h is not None:
            if goal not in on_s:
                s,t=t,s
            return ((X,s+h),(Y,t))
    raise AssertionError(('side branch missing',vertices,lanes,b,p,q))

def record(d):
    bad=[c for c in T if prod((2 if d[e]==3 else d[e]) for e in cross(c))<16]
    assert bad
    c=bad[0]
    a,b,g,i,j,h=interface(c,d)
    mv,me=block(d,c,a)
    marks=(a,port(c,i,a),port(c,j,a))
    small=central_test(mv,me,marks)
    if small:
        fold=''.join(small[v] if c[v]==a else ('B' if c[v]==b else 'C') for v in V)
        return 'fold',fold
    groups,kind=middle(mv,me,marks)
    lanes={}
    def use(groups):
        for word,used in groups:
            for lane in used:
                assert lane not in lanes
                lanes[lane]=word
    use(groups)
    for v,e in ((b,i),(g,j)):
        use(side(*block(d,c,v),v,port(c,e,v),port(c,h,v)))
    # Row l of these three crossing words is one of the four triangle triples.
    labels={h:X,i:'0112',j:'1021'}
    for e,width in enumerate(d):
        if e in labels:
            continue
        w=tuple(lanes.get((e,u),'0000') for u in range(2))
        labels[e]=''.join(str(int(x)+2*int(y)) for x,y in zip(*w))
    return kind,''.join(labels[e] for e in range(15))

def main():
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('output',type=Path,help='new TSV certificate file')
    ap.add_argument('--all-critical',type=Path,help='census.cpp output, checked byte for byte')
    args=ap.parse_args()
    data=critical()
    encoded=''.join(profile(d)+'\n' for d in sorted(data)).encode('ascii')
    print("Sorted critical file SHA-256:",sha256(encoded).hexdigest())
    if args.all_critical:
        assert args.all_critical.read_bytes()==encoded
        print("Full census and critical generator agree byte for byte.")
    else:
        print("External census comparison skipped.")
    counts=Counter()
    weights=Counter()
    lines=['widths\torbit\tkind\tcertificate\n']
    for d,n in orbits(data).items():
        kind,cert=record(d)
        counts[kind]+=1
        weights[kind]+=n
        lines.append(f'{profile(d)}\t{n}\t{kind}\t{cert}\n')
    print('Orbit representatives:',len(lines)-1,dict(sorted(counts.items())))
    print('Labeled profiles:',sum(weights.values()),dict(sorted(weights.items())))
    raw=''.join(lines).encode('ascii')
    print('Certificate TSV SHA-256:',sha256(raw).hexdigest())
    args.output.write_bytes(raw)
if __name__=='__main__':
    main()
