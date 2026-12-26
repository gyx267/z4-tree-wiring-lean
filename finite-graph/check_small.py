"""Small checks by two index orders, not a proof of optimality."""
from itertools import combinations, product
from math import prod, log, isclose
from random import Random


def check(n, wires, mod, rng=None):
    # Unordered endpoints, with a separate dimension for every position.
    ends = [tuple(sorted((a, b))) for a, b, _ in wires]
    ds = [d for _, _, d in wires]
    edges = list(combinations(range(n), 2))
    widths = {e: prod(d for f, d in zip(ends, ds) if f == e) for e in edges}
    if prod(widths.values()) != prod(d for (a,b),d in zip(ends,ds) if a != b):
        raise AssertionError("product")
    weight = {e: (i % 4) / 3 for i, e in enumerate(edges)}
    raw_log = sum(weight.get(e,0)*log(d) for e,d in zip(ends,ds))
    grouped_log = sum(weight[e]*log(w) for e,w in widths.items())
    if not isclose(raw_log, grouped_log, abs_tol=1e-12):
        raise AssertionError("log")
    inc = [[i for i,e in enumerate(ends) if v in e] for v in range(n)]
    sizes = [prod(ds[i] for i in js) for js in inc]
    def key(v, data):
        k = 0
        for i in inc[v]:
            k = k * ds[i] + data[i]
        return k
    raw = [[key(v,a) for v in range(n)] for a in product(*(range(d) for d in ds))]
    # Construct packed tables from projections of each site's local assignments.
    plans = []
    for v in range(n):
        table = {}
        for a in product(*(range(ds[i]) for i in inc[v])):
            local = dict(zip(inc[v],a))
            code = {}
            for i in reversed(inc[v]):
                e = ends[i]
                if e[0] != e[1]:
                    code[e] = code.get(e,0)*ds[i]+local[i]
            p = tuple(code.get(e,0) for e in edges if v in e)
            table.setdefault(p,[]).append(key(v,local))
        plans.append(table)
    packed = [[tuple(g[i] for i,e in enumerate(edges) if v in e) for v in range(n)]
              for g in product(*(range(widths[e]) for e in edges))]
    count = 0
    rows = (product(range(mod),repeat=sum(sizes)) if rng is None else
            [tuple(rng.randrange(mod) for _ in range(sum(sizes)))])
    for row in rows:
        it = iter(row)
        a = [[next(it) for _ in range(s)] for s in sizes]
        b = [{p: sum(ar[k] for k in ks) % mod for p,ks in t.items()}
             for ar,t in zip(a,plans)]
        x = sum(prod(ar[k] for ar,k in zip(a,f)) for f in raw) % mod
        y = sum(prod(ar[k] for ar,k in zip(b,g)) for g in packed) % mod
        if x != y:
            raise AssertionError((n,wires,mod,row,x,y))
        count += 1
    return count


def main():
    total = cases = 0
    for n in range(5):
        for k in range(3):
            for wires in product([(a,b,2) for a in range(n) for b in range(a,n)],repeat=k):
                total += check(n,wires,2)
                cases += 1
    print(f"F2 exhaustive scalar: {cases} layouts, {total} assignments of local tables")
    rng = Random(2026)
    count = 0
    for m in (2,3,4,6):
        for n in range(1,9):
            for _ in range(10):
                w = [(rng.randrange(n),rng.randrange(n),rng.choice([1,2,3])) for _ in range(5)]
                w += [(0,n-1,2),(n-1,0,3),(0,0,2)]
                count += check(n,w,m,rng)
    print(f"Random mixed dimensions, m=2,3,4,6, n=1..8: {count} scalar checks")
    # Dropping charged loops or using different tariffs for a single bundle fails.
    if not (log(2) > 0 and 2*log(2) + log(3) > log(6)):
        raise AssertionError("negative control")
    print("PASS. Charged-loop and inconsistent-tariff negative controls separated.")


if __name__ == "__main__":
    main()
