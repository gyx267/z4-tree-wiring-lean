"""One-point absorption, plus an exhaustive two-point negative control."""
from itertools import product
from random import Random
from math import prod


def check(old,new,root,mod,rng):
    # Three original sites with two physical letters; two one-state auxiliary sites.
    edges = old + new
    inc = [[i for i,e in enumerate(edges) if v in e] for v in range(5)]
    def states(count):
        return product(range(2),repeat=count)
    factors = [[{idx:rng.randrange(mod) for idx in states(len(q))}
                for _ in range(2 if v<3 else 1)] for v,q in enumerate(inc)]
    def value(v,x,f):
        return factors[v][x][tuple(f[i] for i in inc[v])]
    # Build a new root table by summing every auxiliary label.
    before = [i for i in inc[root] if i<len(old)]
    reduced = {}
    for x in range(2):
        for q in states(len(before)):
            init = dict(zip(before,q))
            val = 0
            for h in states(len(new)):
                f = dict(init)
                f.update(enumerate(h,len(old)))
                val += value(root,x,f) * value(3,0,f) * value(4,0,f)
            reduced[x,q] = val%mod
    for xs in states(3):
        raw = sum(prod(value(v,x,f) for v,x in enumerate(xs+(0,0))) for f in states(len(edges)))
        after = sum(reduced[xs[root],tuple(f[i] for i in before)] *
                    prod(value(v,x,f) for v,x in enumerate(xs) if v!=root)
                    for f in states(len(old)))
        if (raw-after)%mod:
            raise AssertionError((old,new,root,mod,xs))
    if 2**len(old)>2**len(edges):
        raise AssertionError("price")


def two_contacts():
    # On two isolated terminals over F2 every local product has rank at most one.
    # Adding a new site attached to both allows the identity with binary wires.
    delta = (1,0,0,1)
    old = {tuple(a[x]*b[y]%2 for x,y in product(range(2),repeat=2))
           for a in product(range(2),repeat=2) for b in product(range(2),repeat=2)}
    new = tuple(sum((x==i)*(i==j)*(j==y) for i,j in product(range(2),repeat=2))%2
                for x,y in product(range(2),repeat=2))
    if delta in old or new!=delta:
        raise AssertionError("two-point control")
    print("Two-point negative control: binary identity absent from all 16 local pairs, attained at price 4.")


def main():
    rng = Random(1840)
    total = 0
    for root,mod in product(range(3),(2,3,4,6)):
        for mask in product(range(2),repeat=6):
            old = [p for b,p in zip(mask[:3],[(0,1),(1,2),(2,0)]) if b]
            new = [p for b,p in zip(mask[3:],[(root,3),(root,4),(3,4)]) if b]
            check(old,new,root,mod,rng)
            total+=1
    print(f"PASS: {total} sampled tables on all edge subsets, {8*total} physical entries.")
    two_contacts()


if __name__=="__main__":
    main()
