#!/usr/bin/env python3
"""Independent finite checks for the mixed-dimension D4 obstruction.

Cut tests are exhaustive here. The support test is an optional finite check
of the smaller 0/1 unique-positive-assignment model; it does NOT prove the
all-fields obstruction, which is the symbolic argument in README.md.
"""
from itertools import product
from math import prod

VERTICES = ("A", "B", "C", "X", "Y")
EDGES = (
    ("AX", "A", "X", 2), ("AY", "A", "Y", 2),
    ("XY", "X", "Y", 2), ("BC", "B", "C", 2),
    ("XB", "X", "B", 3), ("YC", "Y", "C", 3),
)

def colorings2():
    for b, c in product(range(2), repeat=2):
        if b == c == 0:
            continue
        for x, y in product(range(2), repeat=2):
            yield dict(zip(VERTICES, (0,b,c,x,y)))

def colorings3():
    for x,y in product(range(3), repeat=2):
        yield dict(zip(VERTICES, (0,1,2,x,y)))

def cut_product(colors):
    return prod(d for _, a, b, d in EDGES if colors[a] != colors[b])

def bit_cut(colors, upgraded):
    return sum(2 if name == upgraded else 1 for name,a,b,_ in EDGES
               if colors[a] != colors[b])

def cuts():
    t2 = [
        [cut_product(dict(zip(VERTICES,(0,b,c,x,y))))
         for x,y in product(range(2),repeat=2)]
        for b,c in [(0,1),(1,0),(1,1)]
    ]
    t3 = [[cut_product(dict(zip(VERTICES,(0,1,2,x,y)))) for y in range(3)]
          for x in range(3)]
    assert t2 == [[6,8,72,24],[6,72,8,24],[9,12,12,4]], t2
    assert t3 == [[18,72,24],[24,24,16],[72,144,24]], t3
    assert min(map(cut_product,colorings2())) == 4
    assert min(map(cut_product,colorings3())) == 16
    base = prod(d for _,_,_,d in EDGES)
    assert base == 144
    expected = [(2,3),(2,3),(2,3),(2,4),(2,4),(2,4)]
    for (n,_,_,d), ex in zip(EDGES,expected):
        lo = min(bit_cut(c,n) for c in colorings2())
        hi = min(bit_cut(c,n) for c in colorings3())
        assert (lo,hi)==ex, (n,lo,hi)
        print(n, "upgraded to 4: lane cuts", (lo,hi), "width product",base*4//d)
    print("2-cut table",t2)
    print("3-cut table",t3)

def spanning(edges):
    reached = {"A"}
    while True:
        more = set(reached)
        for _,u,v in edges:
            if u in reached or v in reached:
                more.update((u,v))
        if more == reached:
            break
        reached = more
    return {"A","B","C"} <= reached

def route_witnesses():
    # The extra lane is denoted by a prime. Every tree is an edge set
    # whose nonterminal leaves can be dropped.
    for name, t1, t2 in [
        ("BC", ["AX","BC","XB"], ["AY","XY","YC","BC'"]),
        ("XB", ["AX","BC","XB"], ["AY","XY","YC","XB'"]),
        ("YC", ["AY","BC","YC"], ["AX","XY","XB","YC'"]),
    ]:
        available = {n:(n,a,b) for n,a,b,d in EDGES}
        _, a, b = available[name]
        available[name+"'"] = (name+"'",a,b)
        assert len(set(t1)) == len(t1) and len(set(t2)) == len(t2)
        assert not set(t1)&set(t2)
        assert spanning([available[n] for n in t1])
        assert spanning([available[n] for n in t2])
        print("two disjoint spanning subgraphs",name,t1,t2)

def check_support():
    # i,j,k,l are binary labels of AX,AY,XY,BC. u,v are trit
    # labels of XB,YC. Because a,b,c are copies of one of four
    # physical letters, each equal triple must have exactly one
    # positive witness. Distinct letters necessarily use distinct
    # local pairs (i,j) at A, (u,l) at B, (v,l) at C. For if two
    # witnesses had the same local pair, swapping that physical
    # letter alone would create a forbidden unequal triple.
    # Relabel the four letters so A's witness pair is (i,j)=divmod(a,2).
    opts = list(product(range(2),range(3),range(3),range(2))) # k,u,v,l
    count = 0
    def good(S):
        X, Y, B, C = set(),set(),{},{}
        for a,(k,u,v,l) in enumerate(S):
            i,j = divmod(a,2)
            X.add((i,k,u))
            Y.add((j,k,v))
            B[u,l] = a
            C[v,l] = a
        counts = [0]*4
        # Required witness support is contained in every nonnegative
        # realization. Any additional allowed assignment is fatal;
        # we therefore check the minimal local support only.
        for i,k,u in X:
            for j,kk,v in Y:
                if kk != k:
                    continue
                a = 2*i+j
                for l in range(2):
                    b,c = B.get((u,l)),C.get((v,l))
                    if b is None or c is None:
                        continue
                    if not (a == b == c):
                        return False
                    counts[a] += 1
        return counts == [1,1,1,1]
    def rec(S, seen_b, seen_c):
        nonlocal count
        if len(S) == 4:
            count += 1
            assert not good(S), ("unexpected indicator realization", S)
            return
        for k,u,v,l in opts:
            b,c = (u,l),(v,l)
            if b in seen_b or c in seen_c:
                continue
            rec(S+[(k,u,v,l)], seen_b|{b},seen_c|{c})
    rec([],set(),set())
    assert count == 165888, count
    print("0/1 unique-witness support candidates exhausted:",count)

if __name__ == "__main__":
    cuts()
    route_witnesses()
    check_support()
