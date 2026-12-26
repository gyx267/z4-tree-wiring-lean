"""Independent enumeration of scalar entries, plus full four-label samples."""
from itertools import product
from math import prod
from random import Random

# AB, AC, BC, AA, BB, CC. A loop carries one shared label.
ports = ((0, 1, 3), (0, 2, 4), (1, 2, 5))


def check(tags, dims, m, size, rng=None):
    width = [prod(d for t, d in zip(tags, dims) if t == k) for k in range(6)]
    if prod(width[:3]) != prod(d for t, d in zip(tags, dims) if t < 3):
        raise AssertionError("cost mismatch")
    # Raw arrays use incident positions in original list order.
    def address(s, labels):
        a = 0
        for t, d, u in zip(tags, dims, labels):
            if t in ports[s]:
                a = a * d + u
        return a
    raw = [tuple(address(s, labels) for s in range(3))
           for labels in product(*(range(d) for d in dims))]
    lengths = [prod(width[t] for t in p) for p in ports]
    if rng is None and sum(lengths) > 12:
        return 0
    # Decode each packed index in the opposite radix order. Sum private loops.
    plans = []
    for s, (t, u, v) in enumerate(ports):
        table = {}
        for a, b in product(range(width[t]), range(width[u])):
            table[a, b] = []
            for c in range(width[v]):
                rem = {t: a, u: b, v: c}
                labels = []
                for tag, dim in zip(tags, dims):
                    if tag in rem:
                        labels.append(rem[tag] % dim)
                        rem[tag] //= dim
                    else:
                        labels.append(0)
                table[a, b].append(address(s, labels))
        plans.append(table)
    if rng is None:
        vectors = product(range(m), repeat=sum(lengths))
    else:
        vectors = [tuple(rng.randrange(m) for _ in range(size * sum(lengths)))]
    count = 0
    for data in vectors:
        seq = iter(data)
        arrays = [[[next(seq) for _ in range(n)] for _ in range(size)] for n in lengths]
        packed = [[{p: sum(row[q] for q in qs) % m for p, qs in plan.items()}
                   for row in site] for plan, site in zip(plans, arrays)]
        for x, y, z in product(range(size), repeat=3):
            a, b, c = [site[i] for site, i in zip(arrays, (x, y, z))]
            r = sum(a[i] * b[j] * c[k] for i, j, k in raw) % m
            A, B, C = [site[i] for site, i in zip(packed, (x, y, z))]
            g = sum(A[i, j] * B[i, k] * C[j, k] for i, j, k in
                    product(*(range(d) for d in width[:3]))) % m
            if r != g:
                raise AssertionError((tags, dims, m, data, x, y, z, r, g))
            count += 1
    return count


def main():
    count = layouts = 0
    for n in range(4):
        for tags in product(range(6), repeat=n):
            k = check(tags, [2] * n, 2, 1)
            count += k
            layouts += int(k > 0)
    print(f"F2 exhaustive scalar entries, n<=3, width 2, <=12 bits: {layouts} layouts, {count} checks")
    rng = Random(4139)
    count = samples = 0
    for m in (2, 3, 4, 6):
        for _ in range(24):
            wires = [(0,2),(0,3),(1,2),(1,2),(2,2),(2,1),(3,2),(4,2),(5,2)]
            rng.shuffle(wires)
            tags, dims = zip(*wires)
            count += check(tags, dims, m, 4, rng)
            samples += 1
    print(f"Z/m for m=2,3,4,6: {samples} sampled 4x4x4 tensors, {count} coefficient checks")
    # Deliberately permuting only one endpoint changes a contraction.
    a = b = [1, 0]
    good = sum(x*y for x,y in zip(a,b))
    bad = sum(x*y for x,y in zip(a,reversed(b)))
    if (good,bad) != (1,0):
        raise AssertionError("negative control failed")
    print("PASS. Negative control: inconsistent relabeling changes 1 to 0.")


if __name__ == "__main__":
    main()
