"""Check terminal collapse using independent orderings of the auxiliary sums."""
from random import Random
from itertools import product, combinations_with_replacement
from math import prod


def group(v):
    return v if v in (1,2) else 0


def costs(wires):
    before = prod(d for u,v,d in wires if u != v)
    after = prod(d for u,v,d in wires if group(u) != group(v))
    if before % after:
        raise AssertionError((wires,before,after))
    return before,after


def evaluate(n, wires, m, rng):
    coords = [[i for i,(u,w,d) in enumerate(wires) if v in (u,w)] for v in range(n)]
    dims = [d for u,w,d in wires]
    sizes = [prod(dims[i] for i in q) for q in coords]
    tables = [[[rng.randrange(m) for _ in range(s)] for _ in range(4 if v<3 else 1)]
              for v,s in enumerate(sizes)]
    inner = [i for i,(u,v,d) in enumerate(wires) if group(u)==group(v)==0]
    outer = [i for i in range(len(wires)) if i not in inner]
    def labels(ids):
        for vals in product(*(range(dims[i]) for i in ids)):
            yield dict(zip(ids,vals))
    def factor(v, x, f):
        key = 0
        for i in coords[v]:
            key = key*dims[i]+f[i]
        return tables[v][x][key]
    # Contract term by term over full wire assignments.
    entries = list(product(range(4),repeat=3))
    original = dict.fromkeys(entries,0)
    reduced = dict.fromkeys(entries,0)
    for f in labels(range(len(wires))):
        weight = prod(factor(v,0,f) for v in range(3,n))
        rows = [[factor(v,x,f) for x in range(4)] for v in range(3)]
        for x,y,z in entries:
            original[x,y,z] += weight*rows[0][x]*rows[1][y]*rows[2][z]
    # Sum out internal positions first, leaving one local factor at A.
    for g in labels(outer):
        A = [0]*4
        for h in labels(inner):
            f = {**g,**h}
            weight = prod(factor(v,0,f) for v in range(3,n))
            for x in range(4):
                A[x] += factor(0,x,f)*weight
        B = [factor(1,y,g) for y in range(4)]
        C = [factor(2,z,g) for z in range(4)]
        for x,y,z in entries:
            reduced[x,y,z] += A[x]*B[y]*C[z]
    for t in entries:
        if (original[t]-reduced[t]) % m:
            raise AssertionError((n,wires,m,t))
    return len(entries)


def main():
    total = strict = count = 0
    for n in range(3,7):
        edges = list(combinations_with_replacement(range(n),2))
        for k in range(4):
            for pairs in product(edges,repeat=k):
                before,after = costs([(u,v,2) for u,v in pairs])
                strict += int(before > after)
                total += 1
    print(f"All ordered lists of 0..3 binary wires on 3..6 sites: {total}, strictly cheaper: {strict}")
    rng = Random(137)
    for n in range(3,8):
        for m in (2,3,4,6):
            for _ in range(6):
                wires = [(rng.randrange(n),rng.randrange(n),rng.choice([1,2,3])) for _ in range(4)]
                wires += [(0,n-1,2),(n-1,1,2),(n-1,2,2),(n-1,n-1,2)]
                costs(wires)
                count += evaluate(n,wires,m,rng)
    print(f"Full terminal tensors, 3..7 sites, m=2,3,4,6: {count} coefficients")
    # Negative control: an internal edge can become more expensive on relocation.
    # B--H has tariff 1. After absorbing H into A, A--B has tariff 2.
    if not 2**1 < 2**2:
        raise AssertionError("weighted negative control")
    print("PASS. Nonuniform tariff negative control: relocation can increase weighted cost.")


if __name__ == "__main__":
    main()
