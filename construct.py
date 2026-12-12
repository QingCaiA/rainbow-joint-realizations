"""Construct an ordered endpoint colouring. Standard library only."""
from collections import Counter
from itertools import combinations
import argparse
import json
import math
import random


def construct(w):
    if not w or any(type(i) is not int or i < 0 for i in w):
        raise ValueError("Provide a nonempty array of nonnegative integers.")
    k = len(w)
    n = (1 + math.isqrt(1 + 8*sum(w))) // 2
    if n*(n-1)//2 != sum(w) or n < 8*k:
        raise ValueError("Need a triangular total on at least 8k vertices.")
    b = n-4*k
    rest = w.copy()

    def pay(value):
        i = max(range(k), key=rest.__getitem__)
        assert rest[i] >= value
        rest[i] -= value
        return i

    # B-star charges are attached to ranks, before the columns exist.
    q = [pay(4*k-1-j) for j in range(4*k)]
    p = [None]*b
    for i in range((b+1)//2):
        j = b-1-i
        p[i] = p[j] = pay(n-1 if i != j else (n-1)//2)
    assert sum(rest) == 2*k*b
    columns = []
    for count in range(2*k, 0, -1):
        live = [i for i in range(k) if rest[i]]
        assert len(live) <= count
        small = min(live, key=rest.__getitem__)
        if rest[small] < b:
            d, rest[small] = rest[small], 0
            large = pay(b-d)
        else:
            # If all counts are at least b, a full row is affordable.
            d = b
            small = large = pay(b)
        columns.extend([(b-d, small), (d, large)])
    assert not any(rest)
    columns.sort()
    order = []
    j = 0
    for i in range(b+1):
        while j < 4*k and columns[j][0] == i:
            order.append(("B", columns[j][1], q[j]))
            j += 1
        if i < b:
            order.append(("A", p[i], p[i]))
    assert len(order) == n
    return order


def colour(order, x, y):
    if x == y:
        return None
    i, j = sorted((x, y))
    return order[i][2 if order[i][0] == order[j][0] == "B" else 1]


def checked(w):
    order = construct(w)
    n = len(order)
    mass = Counter(colour(order, i, j) for i, j in combinations(range(n), 2))
    assert all(mass[i] == z for i, z in enumerate(w))
    assert all(0 <= i < len(w) for i in mass)
    return order


def selftest():
    rng = random.Random(690061)
    tests = 0
    for k in range(1, 13):
        for n in [8*k, 8*k+1, 9*k+2]:
            m = math.comb(n, 2)
            for j in range(k):
                checked([m if i == j else 0 for i in range(k)])
                tests += 1
            for _ in range(30):
                cuts = sorted([0, m] + [rng.randrange(m+1) for _ in range(k-1)])
                checked([y-x for x, y in zip(cuts, cuts[1:])])
                tests += 1
    for n in [16, 17]:
        m = math.comb(n, 2)
        for i in range(m+1):
            checked([i, m-i])
            tests += 1
    print(f"PASS {tests} ordered histograms, including every k=2 histogram at n=16,17")
    print("Example [10, 30, 260] on 25 vertices")
    print("Ordered triples (side,p,q)")
    print(json.dumps(checked([10, 30, 260])))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quotas", nargs="+", type=int)
    parser.add_argument("--matrix", action="store_true")
    args = parser.parse_args()
    if args.quotas is None:
        selftest()
    else:
        order = checked(args.quotas)
        print(json.dumps(order))
        if args.matrix:
            for i in range(len(order)):
                print(json.dumps([colour(order, i, j) for j in range(len(order))]))
