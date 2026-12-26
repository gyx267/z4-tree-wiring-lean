#!/usr/bin/env python3
"""Independent integer checks for asymptotic-copy/README.md.

AI-developed. No dependencies except the Python 3 standard library.
This is finite testing of the construction and its inequalities, not Lean.
"""
from collections import Counter
from itertools import product, combinations
from math import isqrt, inf
from random import Random

def layer(m):
    sums = Counter(i+j+k for i,j,k in product(range(m), repeat=3))
    g = max(sums, key=lambda x: (sums[x], -x))
    h = [u for u in product(range(m), repeat=3) if sum(u) == g]
    assert len(h)*(3*m-2) >= m**3
    projections = []
    for p in ((0,1),(1,2),(2,0)):
        inv = {(u[p[0]],u[p[1]]):i for i,u in enumerate(h)}
        assert len(inv) == len(h)
        projections.append(inv)
    return g,h,projections

def local(i,j,k,g):
    return i*i+2*i*j, j*j+2*j*(k-g), (k-g)**2+2*(k-g)*i

def check_square():
    count=0
    for m in range(2,17):
        g,h,_=layer(m)
        for i,j,k in product(range(m),repeat=3):
            f=local(i,j,k,g)
            assert sum(f)==(i+j+k-g)**2
            assert max(map(abs,f))<=15*m*m
            count+=1
    return count

def check_tensor(m,t,exhaust_helper=False):
    g,h,proj=layer(m)
    K=15*m*m
    span=2*K*t+1
    L=span*span
    ell=(L-1).bit_length()
    # Every valid code names exactly one helper pair; every padded code is invalid.
    def decode(z):
        if not 0<=z<L:
            return None
        a,b=divmod(z,span)
        return a-K*t,b-K*t
    def encode(u,v):
        assert -K*t<=u<=K*t and -K*t<=v<=K*t
        return (u+K*t)*span+(v+K*t)
    for z in range(1<<ell):
        uv=decode(z)
        if z<L:
            assert uv is not None and encode(*uv)==z
        else:
            assert uv is None
    keys=tuple(product(range(m),repeat=t))
    coeff=Counter()
    edge_assignments=0
    helper_checks=0
    for ii,jj,kk in product(keys,repeat=3):
        I=tuple(zip(ii,jj,kk))
        f=list(map(lambda a:local(*a,g),I))
        A,B,C=map(sum,zip(*f))
        outs=[]
        for p,XY in zip(proj,(zip(ii,jj),zip(jj,kk),zip(kk,ii))):
            out=tuple(p.get(pair,-1) for pair in XY)
            outs.append(None if -1 in out else out)
        candidate=encode(A,B)
        # The A and B tables jointly fix the unique possible helper label.
        # Direct exhaustive helper enumeration in the smallest cases checks this.
        possible=0
        Z=range(1<<ell) if exhaust_helper else (candidate,)
        for z in Z:
            uv=decode(z)
            helper_checks+=1
            if uv is None:
                continue
            u,v=uv
            if u==A and v==B and -u-v==C and all(o is not None for o in outs):
                coeff[tuple(outs)]+=1
                possible+=1
        valid=all(sum(a)==g for a in I)
        assert possible==int(valid), (m,t,I,outs)
        edge_assignments+=1
    expected=tuple(product(range(len(h)),repeat=t))
    assert len(coeff)==len(expected)
    assert all(coeff[(x,x,x)]==1 for x in expected)
    assert all(a==b==c and value==1 for (a,b,c),value in coeff.items())
    return edge_assignments,helper_checks,(1<<ell)

def fw(n,es):
    d=[[inf]*n for _ in range(n)]
    for v in range(n):
        d[v][v]=0
    for u,v,w in es:
        d[u][v]=d[v][u]=min(d[u][v],w)
    for z in range(n):
        for x in range(n):
            for y in range(n):
                d[x][y]=min(d[x][y],d[x][z]+d[z][y])
    return d

def check_ball_loads():
    rng=Random(20261227)
    trials=0
    loads=0
    # Include zero weights, repeated terminal locations and positive weights.
    for n in range(2,9):
        for trial in range(120):
            es=[(v-1,v,rng.randrange(5)) for v in range(1,n)]
            es.extend((u,v,rng.randrange(9)) for u,v in combinations(range(n),2) if rng.randrange(4)==0)
            d=fw(n,es)
            for T in product(range(n),repeat=3):
                if trial>4 and T[0]!=0:
                    continue
                # Radii and edge load are doubled to keep all arithmetic integer.
                rho=[d[T[i]][T[(i+1)%3]]+d[T[i]][T[(i+2)%3]]-d[T[(i+1)%3]][T[(i+2)%3]] for i in range(3)]
                per=sum(d[T[i]][T[(i+1)%3]] for i in range(3))
                assert min(rho)>=0 and sum(rho)==per
                for v in range(n):
                    assert sum(2*d[T[i]][v]<rho[i] for i in range(3))<=1
                for u,v,w in es:
                    L=sum(abs(min(2*d[T[i]][u],rho[i])-min(2*d[T[i]][v],rho[i])) for i in range(3))
                    assert L<=2*w
                    loads+=1
                trials+=1
    return trials,loads

def check_integer_resource_count():
    # Test exact integer ingredients (avoid floating-point logarithms).
    for r in range(1,10001):
        q=1+isqrt(r)+(isqrt(r)**2<r)
        t=(r+2*q-3)//(2*q-2)
        M=1<<q
        L=(30*t*M*M+1)**2
        ell=(L-1).bit_length()
        # If h >= 2**(2q-2), then h**t >= 2**r.
        assert (2*q-2)*t>=r
        # Cruder exact bound: ell <= 4q + 2*ceil(log2 t) + 11.
        assert ell<=4*q+2*(t-1).bit_length()+11
    return 10000

def main():
    print("square identities and local bounds:",check_square())
    E=H=P=0
    for m,t,exhaust in ((2,1,True),(2,2,True),(3,1,False),(4,1,False),(2,3,False)):
        a,b,c=check_tensor(m,t,exhaust)
        E+=a;H+=b;P+=c
        print(f"tensor M={m}, t={t}: {a} edge assignments; {b} helper checks; {c} padded alphabet strings")
    print("total edge assignments, helper checks, padded alphabet strings:",E,H,P)
    print("weighted/repeated-terminal trials and edge-load checks:",*check_ball_loads())
    print("integer finite resource-count cases:",check_integer_resource_count())
    print("all checks passed")

if __name__=="__main__":
    main()
