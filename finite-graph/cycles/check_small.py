"""Independent arithmetic and contraction checks for the three-path cycle."""
from itertools import product
from math import prod
from random import Random


def arithmetic():
    # Necessary conditions only. The achieving triples make this relaxation tight.
    valid = [(a,b,c) for a,b,c in product(range(1,11),repeat=3)
             if min(a*b,a*c,b*c) >= 4]
    count = strict = 0
    for k in range(1,13):
        for i,j in product(range(1,k+1),repeat=2):
            e = min(a**i*b**j*c**k for a,b,c in valid)
            d = min(a**i*b**j*c**k for a,b,c in valid if a*b*c >= 16)
            if (e,d,e<d) != (2**(i+j+min(k,i+j)),4**(i+j),k<i+j):
                raise AssertionError((i,j,k,e,d))
            count += 1
            strict += int(e<d)
    print(f"Relaxation: {count} length triples, widths 1..10, {strict} strict, {count-strict} equal")


def transfer(ds, matrices, m):
    out = [[int(i==j) for j in range(ds[0])] for i in range(ds[0])]
    for mat in matrices:
        out = [[sum(x*y for x,y in zip(row,col)) % m for col in zip(*mat)] for row in out]
    return out


def check(paths, mats, sites, m):
    # Compare enumeration over every original bond with staged matrix products.
    A,B,C = sites
    out = [0]*64
    for labels in product(*(product(*(range(d) for d in ds)) for ds in paths)):
        a,b,c = labels
        scale = prod(mat[p[t]][p[t+1]] for p,ms in zip(labels,mats)
                     for t,mat in enumerate(ms))
        for x,y,z in product(range(4),repeat=3):
            out[x*16+y*4+z] += scale*A[x][a[0]][b[0]]*B[y][a[-1]][c[0]]*C[z][b[-1]][c[-1]]
    out = [x % m for x in out]
    M,N,P = [transfer(ds,ms,m) for ds,ms in zip(paths,mats)]
    for x,y,z in product(range(4),repeat=3):
        a,b,c = paths
        val = sum(A[x][i][j]*B[y][u][k]*C[z][v][w]*M[i][u]*N[j][v]*P[k][w]
                  for i,j,u,k,v,w in product(*(range(d) for d in
                  (a[0],b[0],a[-1],c[0],b[-1],c[-1])))) % m
        if val != out[x*16+y*4+z]:
            raise AssertionError((paths,m,x,y,z))
    return out


def main():
    arithmetic()
    rng = Random(410)
    count = 0
    for m in (2,3,4,6):
        def matrix(a,b):
            return [[rng.randrange(m) for _ in range(b)] for _ in range(a)]
        for _ in range(24):
            paths = [[rng.choice([1,2]) for _ in range(rng.randint(1,3))] for _ in range(3)]
            mats = [[matrix(a,b) for a,b in zip(ds,ds[1:])] for ds in paths]
            a,b,c = paths
            sites = [[matrix(p,q) for _ in range(4)] for p,q in
                     [(a[0],b[0]),(a[-1],c[0]),(b[-1],c[-1])]]
            check(paths,mats,sites,m)
            count += 64
    print(f"Raw bonds vs matrix transfers: {count} scalar checks over Z/2, Z/3, Z/4, Z/6")
    for lengths in [(1,1,2),(1,2,2),(2,2,2),(1,1,3)]:
        i,j,k = lengths
        for copy in (False,True):
            def target(x,y,z):
                return int(x==y==z if copy else
                           (x//2==y//2 and x%2==z//2 and y%2==z%2))
            if copy or k>=i+j:
                A = [[[target(x,y,z) for z in range(4)] for y in range(4)] for x in range(4)]
                B = C = [[[int(x==y)] for y in range(4)] for x in range(4)]
                widths = (4,4,1)
            else:
                A = B = C = [[[int(x==2*y+z) for z in range(2)] for y in range(2)] for x in range(4)]
                widths = (2,2,2)
            paths = [[d]*n for d,n in zip(widths,lengths)]
            mats = [[[[int(x==y) for y in range(d)] for x in range(d)] for _ in range(n-1)]
                    for d,n in zip(widths,lengths)]
            out = check(paths,mats,(A,B,C),6)
            if out != [target(*t) for t in product(range(4),repeat=3)]:
                raise AssertionError("upper witness")
            if prod(prod(ds) for ds in paths) != (4**(i+j) if copy else 2**(i+j+min(k,i+j))):
                raise AssertionError("witness cost")
    print("PASS. Eight full witnesses over Z/6, including C4 equality and C5/C6 separation.")


if __name__ == "__main__":
    main()
