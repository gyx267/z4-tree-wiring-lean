"""Independent finite checks. Python 3.10+, no third-party packages."""
from collections import Counter, deque
from itertools import combinations, product


def bfs(adj, start):
    dist = {start: 0}
    queue = deque([start])
    while queue:
        x = queue.popleft()
        for y in adj[x]:
            if y not in dist:
                dist[y] = dist[x] + 1
                queue.append(y)
    return dist


def edge_mask(edges, side):
    return sum(1 << i for i, (u,v) in enumerate(edges) if side(u) != side(v))


def capacities(m, all_cuts):
    # Exponents 0,1,2 encode widths 1,2,4. For a cut demanding product >=4,
    # replacing 3 by 2 and truncating widths >4 to 4 preserves feasibility.
    # For each edge allocation, record the terminal bipartitions it fails.
    # Here we use bit i of 'bad' for the i-th vertex bipartition.
    bad_min = {}
    for nonzero in range(1 << m):
        ones = nonzero
        missing = sum(1 << i for i,mask in enumerate(all_cuts) if not mask & nonzero)
        single = [(1 << i,mask & nonzero) for i,mask in enumerate(all_cuts)
                  if (mask & nonzero).bit_count() == 1]
        while True:
            bad = missing | sum(flag for flag,bit in single if bit & ones)
            price = 2 * nonzero.bit_count() - ones.bit_count()
            if price < bad_min.get(bad, 100):
                bad_min[bad] = price
            if not ones:
                break
            ones = (ones-1) & nonzero
    return sorted((v,k) for k,v in bad_min.items())


def project(adj):
    # Repeatedly prune leaves to find the unique cycle, then propagate roots.
    work = [set(a) for a in adj]
    q = deque(i for i,a in enumerate(work) if len(a)==1)
    while q:
        i = q.popleft()
        j = work[i].pop()
        work[j].remove(i)
        if len(work[j]) == 1:
            q.append(j)
    cycle = [i for i,a in enumerate(work) if a]
    root = {i:i for i in cycle}
    q = deque(cycle)
    while q:
        i = q.popleft()
        for j in adj[i]:
            if j not in root:
                root[j] = root[i]
                q.append(j)
    order = [cycle[0]]
    while len(order) < len(cycle):
        order.append(next(x for x in work[order[-1]] if x not in order))
    return root, order


def check(n, edges, counts):
    adj = [set() for _ in range(n)]
    for a,b in edges:
        adj[a].add(b)
        adj[b].add(a)
    if len(bfs(adj,0)) != n:
        return
    counts["graphs"] += 1
    m = len(edges)
    ds = [bfs(adj,i) for i in range(n)]
    sides = range(1,1 << (n-1))
    masks = [edge_mask(edges,lambda i: (side >> i)&1) for side in sides]
    costs = capacities(m,masks)
    counts["allocations"] += 3**m
    if m == n:
        root,order = project(adj)
    for t in combinations(range(n),3):
        counts["triples"] += 1
        perimeter = sum(ds[i][j] for i,j in combinations(t,2))
        required = sum(1 << j for j,side in enumerate(sides)
                       if len({(side >> i)&1 for i in t}) > 1)
        cut_price = next(v for v,bad in costs if not bad & required)
        assert cut_price == perimeter, (edges,t,cut_price,perimeter)
        # Independent verification of explicit ball cuts and edge congestion.
        layers = []
        for i in t:
            radius = 2*sum(ds[i][j] for j in t) - perimeter
            for a in range(radius):
                def inside(x):
                    return 2*ds[i][x]+a < radius
                assert {x for x in t if inside(x)} == {i}
                layers.append(edge_mask(edges,inside))
        assert len(layers)==perimeter
        assert all(sum((x>>e)&1 for x in layers)<=2 for e in range(m))
        # Minimum connecting subgraph by edge subsets. A selected edge set
        # connects the triple iff it crosses every separating vertex cut.
        if m != n:
            continue
        C = [mask for i,mask in enumerate(masks) if (required>>i)&1]
        steiner = min(s.bit_count() for s in range(1<<m)
                      if all(s & mask for mask in C))
        # A singleton crossing set witnesses a separating bridge.
        b = len({mask for mask in C if mask.bit_count()==1})
        pts = sorted({order.index(root[i]) for i in t})
        counts[f"roots{len(pts)}"] += 1
        if len(pts)==1:
            assert perimeter == 2*b == 2*steiner
        elif len(pts)==2:
            gap = pts[1]-pts[0]
            delta = min(gap,len(order)-gap)
            assert perimeter == 2*(b+delta) == 2*steiner
            if b > sum(ds[i][root[i]] for i in t if sum(root[j]==root[i] for j in t)==1):
                counts["two_with_branches"] += 1
            if b < sum(ds[i][root[i]] for i in t):
                counts["shared_stem"] += 1
        else:
            i,j,k = pts
            x,y,z = sorted([j-i,k-j,len(order)+i-k])
            assert perimeter == 2*b + x+y+min(z,x+y)
            assert steiner == b+x+y
            assert (perimeter < 2*steiner) == (z < x+y)
            counts["strict" if z < x+y else "equal"] += 1


def tables():
    # Direct sums for moving one of two co-located letters away from a
    # vertex in a triangle. Independent dense array computation.
    from random import Random
    rng = Random(202612)
    tests = 0
    for mod,d,u,v,h in product((2,3,4,6),(1,2,3,4,5),(1,2),(1,2),(1,2)):
        A = {(y,i,j,r):rng.randrange(mod)
             for y,i,j,r in product(range(4),range(u),range(v),range(d))}
        B = {(z,i,k):rng.randrange(mod)
             for z,i,k in product(range(4),range(u),range(h))}
        C = {(j,k):rng.randrange(mod) for j,k in product(range(v),range(h))}
        L = {(x,r):rng.randrange(mod) for x,r in product(range(4),range(d))}
        folded = {(x,y,i,j):sum(A[y,i,j,r]*L[x,r] for r in range(d))%mod
                  for x,y,i,j in product(range(4),range(4),range(u),range(v))}
        bonds = list(product(range(u),range(v),range(h)))
        for x,y,z in product(range(4),repeat=3):
            full = sum(A[y,i,j,r]*B[z,i,k]*C[j,k]*L[x,r]
                       for i,j,k in bonds for r in range(d))
            base = sum(folded[x,y,i,j]*B[z,i,k]*C[j,k] for i,j,k in bonds)
            lifted = sum(folded[r,y,i,j]*B[z,i,k]*C[j,k]*(x==r)
                         for i,j,k in bonds for r in range(4))
            assert full%mod == base%mod == lifted%mod
            tests += 1
    print("PASS: sampled local arrays, direct/folded/lifted entries",tests)


def direct_routes():
    # Check actual coefficients, including overlaps. Each edge has one
    # independent bit per path using it, packed into a single bond label.
    from math import prod
    tests = shared = 0
    for n in (3,4):
        pool = list(combinations(range(n),2))
        for m in range(n-1,len(pool)+1):
            for edges in combinations(pool,m):
                adj = [set() for _ in range(n)]
                for u,v in edges:
                    adj[u].add(v)
                    adj[v].add(u)
                if len(bfs(adj,0)) != n:
                    continue
                for terminals in combinations(range(n),3):
                    slots = [[] for _ in edges]
                    joins = []
                    ends = {}
                    length = 0
                    for a,b in combinations(range(3),2):
                        src,dst = terminals[a],terminals[b]
                        dist = bfs(adj,dst)
                        length += dist[src]
                        x = src
                        seq = []
                        while x != dst:
                            y = min(y for y in adj[x] if dist[y] == dist[x]-1)
                            i = edges.index(tuple(sorted((x,y))))
                            seq.append((i,len(slots[i])))
                            slots[i].append((a,b))
                            x = y
                        joins.extend(zip(seq,seq[1:]))
                        ends[a,b] = seq[0]
                        ends[b,a] = seq[-1]
                    dims = [2**len(group) for group in slots]
                    assert prod(dims) == 2**length
                    shared += max(dims)>2
                    entries = Counter()
                    for labels in product(*(range(d) for d in dims)):
                        def bit(index):
                            i,j = index
                            return (labels[i]>>j)&1
                        if all(bit(i)==bit(j) for i,j in joins):
                            out = tuple(2*bit(ends[i,j])+bit(ends[i,k])
                                        for i,j,k in ((0,1,2),(1,0,2),(2,0,1)))
                            entries[out] += 1
                    for x,y,z in product(range(4),repeat=3):
                        assert entries[x,y,z] == int(x//2==y//2 and x%2==z//2 and y%2==z%2)
                        tests += 1
    print("PASS: direct EPR coefficients",tests,"overlapping-path cases",shared)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    counts = Counter()
    for n in range(3,7):
        edges = list(combinations(range(n),2))
        sizes = range(n-1,len(edges)+1) if n<6 else (n,)
        for m in sizes:
            for selected in combinations(edges,m):
                check(n,selected,counts)
    assert counts["graphs"] == 4 + 38 + 728 + 3660
    print("PASS: all connected simple labeled graphs on 3..5 vertices and all unicyclic ones on 6")
    print(dict(sorted(counts.items())))
    tables()
    direct_routes()


if __name__=="__main__":
    main()
