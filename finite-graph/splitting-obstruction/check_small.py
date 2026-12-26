#!/usr/bin/env python3
"""Exhaustive simple-graph check for the 7-vertex splitting-off obstruction (AI-developed)."""
from itertools import combinations, product

def masks(n, E):
    binary, ternary = set(), set()
    for X in range(1 << n):
        if X & 7 not in (0, 7):
            binary.add(sum(1 << i for i,(u,v) in enumerate(E) if (X >> u & 1) != (X >> v & 1)))
    for rest in product(range(3), repeat=n-3):
        c=(0,1,2)+rest
        ternary.add(sum(1 << i for i,(u,v) in enumerate(E) if c[u]!=c[v]))
    return tuple(binary),tuple(ternary)

def satisfies(m, binary, ternary):
    return all((m & x).bit_count()>=2 for x in binary) and all((m & x).bit_count()>=4 for x in ternary)

def connected(m, E):
    seen=1
    while True:
        old=seen
        for i,(u,v) in enumerate(E):
            if (m >> i & 1) and seen & ((1<<u)|(1<<v)):
                seen |= (1<<u)|(1<<v)
        if seen & 7 == 7:
            return True
        if old==seen:
            return False

def packed(m, E):
    # Each connected subset can be pruned to a Steiner tree.
    # Enumerating the partition into two complementary edge subsets also
    # covers disjoint connected subsets that leave some edges unused.
    x=(m-1)&m
    while x:
        y=m^x
        if x<y and connected(x,E) and connected(y,E):
            return True
        x=(x-1)&m
    return False

def check_n(n):
    E=list(combinations(range(n),2))
    B,T=masks(n,E)
    cnt=1<<len(E)
    feasible=minimal=0
    for m in range(cnt):
        if not satisfies(m,B,T):
            continue
        feasible+=1
        if any(satisfies(m^(1<<i),B,T) for i in range(len(E)) if m>>i&1):
            continue
        minimal+=1
        assert packed(m,E), ("counterexample", n, [e for i,e in enumerate(E) if m>>i&1])
    return cnt,feasible,minimal

def butterfly():
    # A,B,C,U,V,X,W = 0,1,2,3,4,5,6.
    E=[(0,3),(0,4),(1,3),(1,5),(2,4),(2,5),(6,3),(6,4),(6,5)]
    m=(1<<len(E))-1
    B,T=masks(7,E)
    assert min((m&x).bit_count() for x in B)==2
    assert min((m&x).bit_count() for x in T)==4
    assert not packed(m,E)

def main():
    total=[0,0,0]
    for n in range(3,7):
        c=check_n(n)
        print(f"n={n}: total={c[0]}; feasible={c[1]}; deletion-minimal={c[2]}; all minimal pack")
        total=[a+b for a,b in zip(total,c)]
    assert total==[33864,16015,934]
    butterfly()
    print("total, feasible, deletion-minimal:",*total)
    print("7-vertex butterfly: exact 2-cut 2, exact 3-cut 4, no two edge-disjoint Steiner trees")
    print("all checks passed")

if __name__=="__main__":
    main()
