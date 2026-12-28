#!/usr/bin/env python3
"""Independent finite checks for ThreeTerminalD4.revised.md. Python 3.9+, standard library.
No theorem prover, numerical optimizer or network access is used. Assertions must be enabled.
Run with --help for optional source fingerprint checks.
"""
import argparse
import csv
import hashlib
from collections import Counter
from itertools import combinations, product
from math import prod
from pathlib import Path

PINS = {"a": "86b81a0095043e3e3c10bf9feb8a5b99110ba098",
        "c": "9c60fedf1e5cdf5c1dc2692fe1a6caa947af679e"}
BASE = "09e903a76ff0333f34af30c9942671e9e3d1121f3ee5217887f3521544b51e03"
EDGES = ("AX", "AY", "XY", "BC", "XB", "YC")
FOUR = tuple("".join(e) for e in combinations("ABCH", 2))


def cuts(vertices, edges):
    """Enumerate all terminal bipartitions up to reversal and ordered 3-colour cuts."""
    assert vertices[:3] == "ABC"
    def cross(labels):
        col = dict(zip(vertices, labels))
        return tuple(e for e in edges if col[e[0]] != col[e[1]])
    two = [cross((0, b, c) + tail) for b, c in [(0, 1), (1, 0), (1, 1)]
           for tail in product(range(2), repeat=len(vertices)-3)]
    three = [cross((0, 1, 2) + tail)
             for tail in product(range(3), repeat=len(vertices)-3)]
    return two, three


def values(d, partitions):
    return [prod(d[e] for e in cut) for cut in partitions]


def minima(d, lists):
    return tuple(min(values(d, parts)) for parts in lists)


def baseline(d):
    return {e: 1 if w == 1 else 2 if w < 4 else 4 for e, w in d.items()}


def mask_check(dims, rows):
    """Multiply the three local indicator masks and sum all internal labels."""
    pairs = [(0, 1), (1, 2), (2, 0)]
    maps = [{(t[i], t[j]): a for a, t in enumerate(rows)} for i, j in pairs]
    size = len(rows)
    assert all(len(m) == size for m in maps)
    got = Counter()
    for t in product(*(range(w) for w in dims)):
        out = tuple(m.get((t[i], t[j])) for m, (i, j) in zip(maps, pairs))
        if None not in out:
            got[out] += 1
    assert all(got[a, b, c] == int(a == b == c)
               for a, b, c in product(range(size), repeat=3))
    return size ** 3


def triangles():
    t223 = [(0, 0, 0), (0, 1, 1), (1, 0, 2)]
    t233 = [(0, 0, 1), (0, 1, 0), (1, 1, 2), (1, 2, 1)]
    t224 = [(i, j, 2*i+j) for i, j in product(range(2), repeat=2)]
    assert mask_check((2, 2, 3), t223) == 27
    assert mask_check((2, 3, 3), t233) == 64
    assert mask_check((2, 2, 4), t224) == 64
    assert sum(sum(t) == 5 for t in product(range(1, 3), range(1, 3), range(1, 4))) == 4
    def border(e, h, l):
        return e*h - max(0, e+h-l)**2 // 4
    assert [border(2, 2, l) for l in (2, 3)] == [3, 4]
    print("Indicator contractions (223 -> D3, 233 -> D4, 224 -> D4): 27 + 64 + 64 entries OK")
    print("CLVW g=5 leading triples: 4. KMZ border formula on 222, 223: 3, 4")


def five():
    lists = cuts("ABCXY", EDGES)
    original = dict(zip(EDGES, (2, 2, 2, 2, 3, 3)))
    two, three = (values(original, p) for p in lists)
    assert two == [6, 8, 72, 24, 6, 72, 8, 24, 9, 12, 12, 4]
    assert three == [18, 72, 24, 24, 24, 16, 72, 144, 24]
    print("C bipartitions:", [two[i:i+4] for i in range(0, 12, 4)])
    print("C three-block partitions:", [three[i:i+3] for i in range(0, 9, 3)])
    plans = [dict(original, XB=4, YC=2), dict(original, XB=2, YC=4)]
    assert all(plans[0][e]*plans[1][e] <= original[e]**2 for e in EDGES)
    assert minima(baseline(original), lists) == (4, 8)
    assert all(minima(d, lists) == (4, 16) for d in plans)
    print("C rounded plans (4,2) and (2,4) cut minima: (4,16) each. Pointwise product OK")


def one_helper():
    """Try every capped simple four-vertex input and every bad helper assignment."""
    parts = cuts("ABCH", FOUR)
    stats = Counter()
    def edge(a, b):
        return "".join(sorted([a, b]))
    for widths in product(range(1, 5), repeat=6):
        d = dict(zip(FOUR, widths))
        u, v = minima(d, parts)
        if u < 4 or v < 16:
            stats["cut failure"] += 1
            continue
        b = baseline(d)
        assert minima(b, parts)[0] >= 4
        bad = [a for a, x in zip("ABC", values(b, parts[1])) if x < 16]
        if not bad:
            stats["binary sufficient"] += 1
            continue
        stats["triangle reduction"] += 1
        for a in bad:
            t, u = [z for z in "ABC" if z != a]
            assert 2 <= d[edge(t, u)] <= 3
            reduced = [d[edge(t, u)]]
            via = 0
            for z in (t, u):
                direct, helper = d[edge(a, z)], d[edge("H", z)]
                assert 2 <= direct*helper <= 3
                via += int(helper > 1)
                reduced.append(direct*helper)
            if via == 1:
                for i, z in enumerate((t, u), start=1):
                    if d[edge("H", z)] > 1:
                        reduced[i] = min(reduced[i], d[edge("H", a)])
            if via == 2:
                assert d[edge("H", a)] == 4
            assert all(x >= y for x, y in zip(sorted(reduced), (2, 3, 3)))
            stats["bad assignments via " + str(via)] += 1
    assert sum(stats[k] for k in ["cut failure", "binary sufficient", "triangle reduction"]) == 4096
    print("All 4096 capped four-vertex inputs:", dict(sorted(stats.items())))


def butterfly():
    edges = ("AU", "UB", "AV", "VC", "BX", "XC", "UW", "VW", "WX")
    vertices = "ABCUVWX"
    tariff = dict(zip(edges, [2]*6 + [1]*3))
    def steiner(subset):
        seen = {"A"}
        for _ in vertices:
            for e in subset:
                if seen.intersection(e):
                    seen.update(e)
        return set("ABC") <= seen
    tree = min(sum(tariff[e] for e in sub) for n in range(len(edges)+1)
               for sub in combinations(edges, n) if steiner(sub))
    d = {(v, u): 0 if v == u else 100 for v in vertices for u in vertices}
    for e in edges:
        a, b = e
        d[a, b] = d[b, a] = tariff[e]
    for k, i, j in product(vertices, repeat=3):
        d[i, j] = min(d[i, j], d[i, k]+d[k, j])
    def s(a, b, w):
        return min(d[a, u]+d[b, u]+d[w, u] for u in vertices)
    formula = min(sum(s(a, b, w) for a, b in combinations("ABC", 2)) for w in vertices)
    parts = cuts(vertices, edges)
    # Keep only distinct inclusion-minimal cut supports for a separate integer search.
    def antichain(cuts_):
        masks = {tuple(edges.index(e) for e in c) for c in cuts_}
        return sorted(x for x in masks if not any(set(y) < set(x) for y in masks))
    pairs, triples = map(antichain, parts)
    feasible = [k for k in product(range(3), repeat=9)
                if all(sum(k[i] for i in c) >= 2 for c in pairs)
                and all(sum(k[i] for i in c) >= 4 for c in triples)]
    cutopt = min(sum(w*tariff[e] for e, w in zip(edges, k)) for k in feasible)
    assert (tree, formula, cutopt) == (8, 15, 15)
    print("Butterfly: 512 subgraphs, tree 8. Metric 15. 19683 integer plans, cut optimum 15")


def orientations():
    """Check the orientation assertion by enumerating directed allocations independently."""
    for vs, cap in [("ABCH", 2), ("ABCXY", 1)]:
        edges = tuple("".join(t) for t in combinations(vs, 2))
        parts = cuts(vs, edges)
        eidx = {edge: i for i, edge in enumerate(edges)}
        oriented = set()
        examined = 0
        for f in product([(i, j) for i in range(cap+1) for j in range(cap+1-i)],
                         repeat=len(edges)):
            examined += 1
            counts = tuple(x+y for x, y in f)
            if counts in oriented:
                continue
            # A receiver has two arc-disjoint paths iff every incoming cut has size >=2.
            # Count along each orientation, independently of the 3-block test below.
            def incoming(cross):
                left = {"A"} | {v for v in vs[1:] if "A"+v not in cross}
                return sum(f[eidx[e]][0 if e[0] in left else 1] for e in cross)
            if all(incoming(c) >= 2 for c in parts[0]):
                oriented.add(counts)
        predicted = {k for k in product(range(cap+1), repeat=len(edges))
                     if all(sum(k[eidx[e]] for e in cross) >= bound
                            for cuts_, bound in zip(parts, (2, 4)) for cross in cuts_)}
        assert oriented == predicted
        print(f"Orientation {len(vs)} vertices, lane cap {cap}: "
              f"{examined} assignments, {len(predicted)}/{(cap+1)**len(edges)} profiles feasible")


def folds():
    """Every set partition of C except the singleton partition, including merged marks."""
    def partitions(blocks):
        if len(blocks) == 5:
            yield blocks
            return
        for x in range(max(blocks)+2):
            yield from partitions(blocks+(x,))
    original = dict(zip(EDGES, (2, 2, 2, 2, 3, 3)))
    results = Counter()
    for a in partitions((0,)):
        n, marks = max(a)+1, len(set(a[:3]))
        if n == 5:
            continue
        results[marks] += 1
        def value(col, binary=False):
            c = dict(zip("ABCXY", [col[i] for i in a]))
            d = baseline(original) if binary else original
            return prod(w for (u, v), w in d.items() if c[u] != c[v])
        if marks >= 2:
            two = [c for c in product(range(2), repeat=n) if not c[0]
                   and any(c[i] for i in a[:3])]
            assert min(value(c) for c in two) >= 4
            assert min(value(c, True) for c in two) >= 4
        if marks == 3:
            three = [c for c in product(range(3), repeat=n)
                     if all(c[a[i]] == i for i in range(3))]
            assert min(value(c) for c in three) >= 16
    assert sum(results.values()) == 51
    print("Proper folds of C satisfying product cuts by number of distinct marks:",
          dict(sorted(results.items())))


def fingerprints(args):
    if args.base:
        assert hashlib.sha256(args.base.read_bytes()).hexdigest() == BASE
        print("Original manuscript SHA-256 OK", BASE)
    path = Path(__file__).with_name("LeanSources.tsv")
    with path.open(encoding="utf-8", newline="") as f:
        entries = list(csv.DictReader(f, delimiter="\t"))
    for run, count in [("a", 39), ("c", 27)]:
        rows = [r for r in entries if r["run"] == run]
        assert len(rows) == len(set(r["path"] for r in rows)) == count
        root = args.metric_root if run == "a" else args.trit_root
        if root:
            for row in rows:
                relative = Path(row["path"])
                assert not relative.is_absolute() and ".." not in relative.parts
                p = root / (relative.name if args.flat else relative)
                assert hashlib.sha256(p.read_bytes()).hexdigest() == row["sha256"], relative
            print(f"{run}: {count} source SHA-256 matches ({PINS[run]})")
        else:
            print(f"{run}: {count} manifest entries. No source directory supplied, content check skipped")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions and run Python without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=Path, help="path to unchanged ThreeTerminalD4.md")
    parser.add_argument("--metric-root", type=Path, help="checkout of metric commit " + PINS["a"])
    parser.add_argument("--trit-root", type=Path, help="checkout of trit commit " + PINS["c"])
    parser.add_argument("--flat", action="store_true", help="source snapshots flattened by basename")
    fingerprints(parser.parse_args())
    triangles()
    five()
    one_helper()
    butterfly()
    orientations()
    folds()
    print("PASS. These finite checks do not prove the universal claims or rerun Lean.")
