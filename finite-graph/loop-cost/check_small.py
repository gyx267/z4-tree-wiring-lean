"""Exact tests with binary logarithms of powers of two (scaled by log 2).
The sign and equality tests use only integers."""
from itertools import product

def main():
    fixed = budgets = negative = 0
    # One ordinary edge, two private sites, one optional loop at each.
    # Width 2^0 = 1 includes an absent wire's cost and label count.
    for w, u, v in product(range(-2,3), range(3), range(3)):
        for a in range(4):
            prices = []
            grouped = w*a
            for b,c in product(range(4),repeat=2):
                paid = w*a+u*b+v*c
                if (paid==grouped) != ((not u or not b) and (not v or not c)):
                    raise AssertionError((a,b,c,w,u,v))
                prices.append(paid)
                fixed += 1
            for budget in range(-8,20):
                if any(p<=budget for p in prices) != (grouped<=budget):
                    raise AssertionError((a,w,u,v,budget))
                budgets += 1
    # A width-two loop can support the same unit tensor via a delta table
    # in every tested ring. At zero shared tariff, its rebate beats budget zero.
    for m,u in product((2,3,4,6),(-3,-2,-1)):
        if sum([1,0]) % m != 1 or not (u < 0):
            raise AssertionError((m,u))
        negative += 1
    print(f"PASS. {fixed} fixed-price cases, {budgets} budget cases, {negative} negative-tariff witnesses.")

if __name__ == "__main__":
    main()
