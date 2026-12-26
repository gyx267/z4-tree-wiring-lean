#!/usr/bin/env python3
"""Construct a checkable certificate for the 9-edge butterfly cut relaxation.

The output proofs use only the Lean kernel for their finite computations.
No correctness assumption on adjacency pruning or this generator is needed.
"""
from itertools import product
from math import gcd
from pathlib import Path
import argparse

TWO = [3,20,40,70,137,268,81,292,161,162,280,82,204,390,329,401,353,228,354,402,216]
THREE = [60,300,169,43,163,284,86,83,23,121,182,361,422,236,110,230,358,355,295,345,406,409,283,403,220,217,157]
TREES = [15,53,58,205,206,246,249,347,357,366,369,410,413,423,434,473,486]
BASIS = [tuple(int(i == j) for i in range(10)) for j in range(10)]
CUTS = [(m, 2) for m in TWO] + [(m, 4) for m in THREE]
FORMS = [tuple((m >> i) & 1 for i in range(9)) + (-b,) for m,b in CUTS]


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def primitive(v):
    f = gcd(*v)
    return (tuple(x//f for x in v) if f else v),f


def greedy(raw, rays, forms):
    """Return D and coefficients with D * raw = sum_i coeff_i * rays_i."""
    v,g = primitive(raw)
    if v in rays:
        return 1,[(rays.index(v),g)],0
    D = 1
    scale = g
    coeff = {}
    steps = 0
    while any(v):
        steps += 1
        if steps > 10:
            raise ValueError("no descent")
        slack = [dot(f,v) for f in forms]
        for i,r in enumerate(rays):
            vals = [dot(f,r) for f in forms]
            if any(x == 0 and y != 0 for x,y in zip(slack,vals)):
                continue
            a,b = 1,0
            for x,y in zip(slack,vals):
                if y > 0 and x*b < a*y:
                    a,b = x,y
            if min(a,b) <= 0:
                raise ValueError("invalid step")
            residual = tuple(b*x-a*y for x,y in zip(v,r))
            if min(dot(f,residual) for f in forms) < 0:
                raise ValueError("bad residual")
            coeff = {j:b*k for j,k in coeff.items()}
            coeff[i] = coeff.get(i,0)+scale*a
            D *= b
            v,g = primitive(residual)
            scale *= g
            break
        else:
            raise ValueError("no decomposition")
    f = gcd(D,*coeff.values())
    return D//f, sorted((i,k//f) for i,k in coeff.items()),steps


def stage(old,k):
    prev = BASIS + FORMS[:k]
    f = FORMS[k]
    val = [dot(f,r) for r in old]
    acts = [frozenset(i for i,h in enumerate(prev) if dot(r,h)==0) for r in old]
    new = [r for r,x in zip(old,val) if x>=0]
    pairs = []
    for i,j in product(range(len(old)),repeat=2):
        if not val[i]>0>val[j]:
            continue
        raw = tuple(-val[j]*x+val[i]*y for x,y in zip(old[i],old[j]))
        pairs.append((i,j,raw))
        tight = acts[i] & acts[j]
        if not any(tight <= act for a,act in enumerate(acts) if a not in (i,j)):
            q,_ = primitive(raw)
            if q not in new:
                new.append(q)
    cs = []
    omitted = steps = 0
    for i,j,raw in pairs:
        den,terms,n = greedy(raw,new,prev+[f])
        if den<=0 or not all(den*x==sum(c*new[t][a] for t,c in terms)
                             for a,x in enumerate(raw)):
            raise ValueError("pair equation")
        cs.append((i,j,den,terms))
        omitted += n>0
        steps += n
    return new,cs,omitted,steps


def vec(v):
    return "["+",".join(str(x) for x in v)+"]"


def certificate(c):
    i,j,d,ts = c
    return f"⟨{i},{j},{d},[{','.join(f'({a},{b})' for a,b in ts)}]⟩"


def data(k,new,certs):
    m,b = CUTS[k]
    lines = [f"noncomputable def r{k+1} : Rows :=\n  ["+",\n   ".join(map(vec,new))+"]"]
    chunks = []
    step = 10
    for i in range(0,len(certs),step):
        name = f"s{k}c{i//step}"
        chunks.append(name)
        lines.append(f"noncomputable def {name} : List Cert :=\n  ["+
                     ",\n   ".join(map(certificate,certs[i:i+step]))+"]")
        lines.append(f"theorem {name}ok : {name}.all (testPair r{k} r{k+1} ({m},{b})) = true := by decide")
    allcs = " ++ ".join(chunks) if chunks else "[]"
    lines.append(f"noncomputable def s{k} : List Cert := {allcs}")
    allproof = ("simp only [s"+str(k)+", List.all_append, "+", ".join(c+"ok" for c in chunks)+
                ", Bool.and_self]") if len(chunks)>1 else ("exact "+chunks[0]+"ok" if chunks else "rfl")
    lines.append(f"""theorem s{k}all : s{k}.all (testPair r{k} r{k+1} ({m},{b})) = true := by
  {allproof}
theorem s{k}cov : covers r{k} ({m},{b}) s{k} = true := by decide
theorem s{k}keep : retained r{k} r{k+1} ({m},{b}) = true := by decide
theorem s{k}dims : dims r{k+1} = true := by decide
theorem s{k}indices : validTerms r{k+1} s{k} = true := by decide
theorem ok{k} : GoodStage r{k} r{k+1} ({m},{b}) :=
  ⟨s{k},s{k}all,s{k}cov,s{k}keep,s{k}dims,s{k}indices⟩""")
    return "\n\n".join(lines)


def generate(out,count):
    old = BASIS
    total = skipped = steps = 0
    size = 6
    for k in range(count):
        if k%size == 0:
            i = k//size
            before = "ConeCheck" if i==0 else f"ConePart{i-1}"
            buf = [f"""import {before}

-- Generated by generate.py. All tests run by kernel reduction.
namespace TriangleGap.Cone9
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000"""]
            if k==0:
                buf.append("noncomputable def r0 : Rows := startRows")
        new,certs,omit,n = stage(old,k)
        total += len(certs)
        skipped += omit
        steps += n
        print(f"stage {k:2}   rows {len(old):2} -> {len(new):2}   pairs {len(certs):3}   decomposed {omit:3}   steps {n:4}")
        buf.append(data(k,new,certs))
        old = new
        if k==47:
            final = BASIS[:9]+[(1,)*10]+[tuple(2*((m>>e)&1) for e in range(9))+(1,) for m in TREES]
            if len(old)!=27 or set(old)!=set(final):
                raise ValueError("unexpected final rays")
            term = ".done r48"
            for j in reversed(range(48)):
                term = f".next ok{j} ({term})"
            buf.append("""theorem terminal : finalCheck r48 = true := by decide
theorem complete_chain : Chain startRows forms r48 :=
  """+term)
        if (k+1)%size == 0 or k==count-1:
            buf.append("end TriangleGap.Cone9\n")
            (out/f"ConePart{i}.lean").write_text("\n\n".join(buf), encoding="utf8")
    print(f"Totals {total} pairs, {skipped} decomposed, {steps} steps, {len(old)} terminal rays")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("output",type=Path)
    ap.add_argument("--count",type=int,default=48)
    args = ap.parse_args()
    args.output.mkdir(exist_ok=True,parents=True)
    generate(args.output,args.count)
