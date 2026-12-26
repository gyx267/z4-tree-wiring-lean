"""Raw wire sum vs explicit path transfers, including mixed widths and loops."""
from itertools import product
from math import prod,log,isclose
from random import Random

def check(lens, wires, m, rng):
    paths = []
    n = 3
    for (s,t),length in zip([(0,1),(0,2),(1,2)],lens):
        paths.append([s]+list(range(n,n+length-1))+[t])
        n += length-1
    edges = [(a,b) for p in paths for a,b in zip(p,p[1:])]
    assert len(edges)==n
    # External list tags below n denote edges. Others denote private loops.
    ends = [edges[t] if t<n else (t-n,t-n) for t,d in wires]
    dims = [d for _,d in wires]
    inc = [[i for i,e in enumerate(ends) if v in e] for v in range(n)]
    pairs = [[e for e,uv in enumerate(edges) if v in uv] for v in range(n)]
    assert all(len(p)==2 for p in pairs)
    widths = [prod(d for t,d in wires if t==e) for e in range(n)]
    price = prod(d for (a,b),d in zip(ends,dims) if a!=b)
    assert price == prod(widths)
    assert isclose(log(price),sum(log(d) for (a,b),d in zip(ends,dims) if a!=b),abs_tol=1e-12)
    def configs(seq):
        return product(*(range(dims[i]) for i in seq))
    tables = [[{idx:rng.randrange(m) for idx in configs(inc[v])}
               for _ in range(4 if v<3 else 1)] for v in range(n)]
    # Direct evaluation. Every original wire has an independent coordinate.
    entries = list(product(range(4),repeat=3))
    out = dict.fromkeys(entries,0)
    for f in configs(range(len(wires))):
        rows = [[r[tuple(f[i] for i in js)] for r in table]
                for table,js in zip(tables,inc)]
        h = prod(r[0] for r in rows[3:])
        for x,y,z in entries:
            out[x,y,z] += h*rows[0][x]*rows[1][y]*rows[2][z]
    # Sum private loops locally and encode parallel labels in reverse order.
    factors = []
    for v,table in enumerate(tables):
        packed = []
        for row in table:
            a = {}
            for idx,val in row.items():
                code = {e:0 for e in pairs[v]}
                for t,i in reversed(list(zip(idx,inc[v]))):
                    e,d = wires[i]
                    if e<n:
                        code[e] = code[e]*d+t
                key = tuple(code.values())
                a[key] = (a.get(key,0)+val)%m
            packed.append(a)
        factors.append(packed)
    # Path transfer matrices start at the identity on the first edge.
    tr = []
    e = 0
    for path in paths:
        D = widths[e]
        mat = [[int(x==y) for y in range(D)] for x in range(D)]
        for v in path[1:-1]:
            e+=1
            mat = [[sum(w*factors[v][0][j,k] for j,w in enumerate(row))%m
                    for k in range(widths[e])] for row in mat]
        tr.append(mat)
        e+=1
    M,N,P = tr
    A,B,C = factors[:3]
    for t in entries:
        x,y,z = t
        f = sum(r*s*q*M[i][u]*N[j][v]*P[k][w]
                for (i,j),r in A[x].items() for (u,k),s in B[y].items()
                for (v,w),q in C[z].items())
        if (f-out[t])%m:
            raise AssertionError((lens,wires,m,t,f,out[t]))

def main():
    rng = Random(9402)
    count = 0
    for lens in product(range(1,4),repeat=3):
        n = sum(lens)
        for m in (2,3,4,6):
            tests = [[],[(rng.randrange(n),2) for _ in range(5)],
                     [(t,2) for t in range(n)],
                     [(0,2),(0,3),(n-1,2),(n,2),(2*n-1,2),(1,1)]]
            for wires in tests:
                rng.shuffle(wires)
                check(lens,wires,m,rng)
                count+=1
    print(f"PASS: {count} full tensors, {64*count} coefficients; 27 ordered length triples, m=2,3,4,6.")

if __name__=="__main__":
    main()
