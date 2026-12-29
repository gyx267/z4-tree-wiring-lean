#!/usr/bin/env python3
"""Verify the six-point certificates directly. No import of either generator.

For each orbit check every relevant cut, every five-block map and either
a specific dominated fold or the full contraction of the given local tables.
This verifies the negative side conditional only on the pinned five-vertex
obstruction and ordinary folding/padding. The all-profile census is separate.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import argparse
import csv

NAMES="ABCXYZ"
E=[''.join(pair) for pair in combinations(NAMES,2)]
EDGES=[tuple(NAMES.index(v) for v in e) for e in E]
POS={frozenset(e):i for i,e in enumerate(E)}
LOCAL=[[i for i,e in enumerate(E) if v in e] for v in NAMES]
C={frozenset(k):v for k,v in {'AX':2,'AY':2,'XY':2,'BC':2,'BX':3,'CY':3}.items()}
MAPS=[''.join(m+h) for m in permutations('ABC') for h in product('ABCXY',repeat=3)
      if 'X' in h and 'Y' in h]
ACTIONS=[[POS[frozenset([w[i],w[j]])] for i,j in EDGES]
         for m in permutations('ABC') for h in permutations('XYZ') for w in [m+h]]
CUT2=[tuple(k for k,(i,j) in enumerate(EDGES) if p[i]!=p[j])
      for p in product('ab',repeat=6) if p[0]=='a' and len(set(p[:3]))>1]
CUT3=[tuple(k for k,(i,j) in enumerate(EDGES) if p[i]!=p[j])
      for p in product('abc',repeat=6) if ''.join(p[:3])=='abc']

def fold_rules(word):
    # Group every pair of blocks independently. Pairs missing in C have capacity 1.
    rules={}
    for k,(i,j) in enumerate(EDGES):
        if word[i]!=word[j]:
            rules.setdefault(frozenset((word[i],word[j])),[]).append(k)
    assert len(rules)==10
    return sorted((C.get(key,1),indices) for key,indices in rules.items())
RULES={w:fold_rules(w) for w in MAPS}

def folds(d):
    return [w for w,rules in RULES.items()
            if all(prod(d[i] for i in js)<=cap for cap,js in rules)]

def contract(d,certificate):
    """Natural join of six local 0/1 relations, counting multiplicities.

    Physical output is part of a terminal row. Local masks at helpers are SETS.
    Every compatible choice of rows fixes every edge label and vice versa.
    """
    assert len(certificate)==60 and all(ch in '0123' for ch in certificate)
    words=[list(map(int,certificate[i:i+4])) for i in range(0,60,4)]
    assert all(max(w)<n for w,n in zip(words,d))
    masks=[]
    for i in range(6):
        rows={(l if i<3 else -1,tuple(words[e][l] for e in LOCAL[i])) for l in range(4)}
        masks.append(sorted(rows))
    counts=Counter()
    def visit(i,assigned,physical):
        if i==6:
            assert len(assigned)==15
            counts[physical]+=1
            return
        for value,row in masks[i]:
            if any(e in assigned and assigned[e]!=t for e,t in zip(LOCAL[i],row)):
                continue
            new=assigned.copy()
            new.update(zip(LOCAL[i],row))
            visit(i+1,new,physical+((value,) if i<3 else ()))
    visit(0,{},())
    for a,b,c in product(range(4),repeat=3):
        assert counts[a,b,c]==int(a==b==c),(a,b,c,counts)
    return 64

def verify(tsv,external):
    assert (len(MAPS),len(RULES),len(ACTIONS),len(CUT2),len(CUT3))==(144,144,36,24,27)
    covered=set()
    orbits=Counter()
    labeled=Counter()
    folded=Counter()
    checked=0
    with tsv.open(encoding='ascii',newline='') as f:
        reader=csv.reader(f,delimiter='\t')
        assert next(reader)==['widths','orbit','kind','certificate']
        for w,n,k,c in reader:
            assert len(w)==15 and w.count('3')==2 and set(w)<=set('1234')
            d=list(map(int,w))
            assert all(prod(d[i] for i in js)>=4 for js in CUT2)
            assert all(prod(d[i] for i in js)>=16 for js in CUT3)
            assert any(prod(2 if d[i]==3 else d[i] for i in js)<16 for js in CUT3)
            orbit={''.join(w[i] for i in p) for p in ACTIONS}
            assert w==min(orbit) and str(len(orbit))==n and covered.isdisjoint(orbit)
            covered.update(orbit)
            options=folds(d)
            if options:
                assert k=='fold' and c in options
                assert all(prod(d[i] for i in js)==cap for f in options for cap,js in RULES[f])
                folded[len(options)]+=1
            else:
                assert k in ('pair','parity')
                checked+=contract(d,c)
            orbits[k]+=1
            labeled[k]+=int(n)
    raw=''.join(s+'\n' for s in sorted(covered)).encode('ascii')
    fingerprint=sha256(raw).hexdigest()
    assert fingerprint=='84d8073de0b3a59b7e25a508f5c66242b2ad4a8445e04a06b531ecbee631c294'
    if external:
        assert external.read_bytes()==raw
        print('Exact orbit expansion equals the full census file.')
    else:
        print('Census digest checked. No external census file supplied.')
    print('Expanded SHA-256:',fingerprint)
    print('Checked orbits:',sum(orbits.values()),dict(sorted(orbits.items())))
    print('Labeled profiles:',len(covered),dict(sorted(labeled.items())))
    print('Direct five-map checks:',len(MAPS)*sum(orbits.values()))
    print('Negative orbits by number of valid maps:',dict(sorted(folded.items())))
    print('All dominated images here equal the five-vertex dimensions.')
    print('Verified physical entries by exact integer contraction:',checked)
    print('PASS. The finite comparison uses no numerical tensor search.')

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('certificates',nargs='?',type=Path,default=Path(__file__).with_name('six.tsv'))
    ap.add_argument('--all-critical',type=Path)
    opt=ap.parse_args()
    verify(opt.certificates,opt.all_critical)
