"""Finite tests. The answers are diagnostics, never certificates for Lean."""
import argparse
import json
from itertools import product, combinations


def parse(data):
    n = data["vertices"]
    if type(n) is not int or n < 0:
        raise ValueError("vertices should be a nonnegative integer")
    m = [[0]*n for _ in range(n)]
    for x, y, w in data["edges"]:
        if not (type(x) is type(y) is type(w) is int and 0 <= x < n and 0 <= y < n
                and x != y and w > 0 and not m[x][y]):
            raise ValueError("use one triple [x,y,multiplicity] per distinct pair")
        m[x][y] = m[y][x] = w
    return m


def peel(vertices, valid):
    pending = set(vertices)
    order = []
    while pending:
        x = next((x for x in sorted(pending) if valid(x, pending)), None)
        if x is None:
            return None
        pending.remove(x)
        order.append(x)
    return order


def options(m, checked):
    return (s for s in product((0, 1), repeat=len(m)) if all(
        checked(m[x][y], s[x], s[y]) for x, y in combinations(range(len(m)), 2)))


def legal(d, x, y):
    return x != y or d <= 1+x


def base(m):
    V = range(len(m))
    bip = next(options(m, lambda d, x, y: not d or x != y), None)
    triple = next(options(m, lambda d, x, y: d < 3 or x != y), None)
    check = next(options(m, legal), None)
    layered = None
    for s in options(m, legal):
        r = peel(V, lambda x, T: sum(m[x][y] for y in T if s[y] == s[x]) <= 1+s[x])
        if r is not None:
            layered = dict(side=s, order=r)
            break
    dense = next((T for size in range(1, len(m)+1) for T in combinations(V, size)
                  if sum(m[x][y] for x, y in combinations(T, 2)) >= 2*size), None)
    cover = all(d >= 3 or (d == 2 and any(m[u][v] >= 2 and m[x][u] >= 3 and m[y][v] >= 3
                 for u in V for v in V)) for x, y in combinations(V, 2) if (d := m[x][y]))
    if not layered:
        conclusion = "linear"
    elif bip is not None and dense:
        conclusion = "order k^(4/3)"
    elif bip is not None:
        conclusion = "all qualifying starts exceed c_F k^(4/3)"
    else:
        conclusion = "undecided"
    return dict(bipartition=bip, triple_bipartition=triple, legal=check, layered=layered,
                dense_set=dense, covered=cover, conclusion=conclusion)


def target(m):
    if any(max(row, default=0) > 1 for row in m):
        raise ValueError("target mode accepts only multiplicity one")
    V = range(len(m))
    N = [{y for y in V if m[x][y]} for x in V]
    d = [[int(y in N[x])+len(N[x] & N[y]) for y in V] for x in V]
    slots = ordered = None
    for s in options(d, legal):
        def valid(x, T):
            ns = N[x] & T
            return len({s[x]*s[y] for y in ns}) == len(ns)
        order = peel(V, valid)
        if order is not None:
            slots = dict(side=s, order=order)
            break
    for s in product((0, 1), repeat=len(m)):
        L = {x for x in V if s[x]}
        R = set(V)-L
        a = peel(L, lambda x, T: len(N[x]&T) <= 1 and len(N[x] & (T|R)) <= 2)
        if a is None:
            continue
        b = peel(R, lambda x, T: len(N[x]&T) <= 1)
        if b is not None:
            ordered = dict(rows=a, remainder=b)
            break
    return dict(slots=slots, ordered=ordered,
                conclusion="undecided" if slots and ordered else "linear")


def demo():
    def run(name, n, edges, expected, fn=base):
        res = fn(parse(dict(vertices=n, edges=edges)))
        assert res["conclusion"] == expected, name
        print(name, json.dumps(res, separators=(",", ":")))
        return res
    for n, t, expected in [(5, 1, "undecided"), (6, 1, "linear"),
                           (4, 2, "linear"), (3, 3, "linear")]:
        run(f"K{n} x{t}", n, [(i, j, t) for i, j in combinations(range(n), 2)], expected)
    run("triple square", 4, [(i, (i+1)%4, 3) for i in range(4)], "order k^(4/3)")
    run("mixed square", 4, [(0, 1, 2), (1, 2, 3), (2, 3, 2), (3, 0, 3)], "order k^(4/3)")
    prism = [(i, i+3, 3) for i in range(3)] + [(i+u, j+u, 2) for u in (0, 3)
             for i, j in combinations(range(3), 2)]
    res = run("mixed prism", 6, prism, "linear")
    assert res["covered"] and res["triple_bipartition"] and res["legal"] is None
    a = [(0, 1, 3), (0, 2, 3), (1, 2, 2)]
    run("one piece", 3, a, "undecided")
    run("opposite roles", 5, a+[(3, 0, 3), (3, 4, 3), (0, 4, 2)], "linear")
    edges = [(x, y, 1) for x, y in combinations(range(3), 2)]
    run("ordinary triangle", 3, edges, "undecided", target)
    hubs = [(u, 3+3*j+i, 1) for j, pair in enumerate(combinations(range(3), 2))
            for u in pair for i in range(3)]
    result = run("subdivided triple triangle", 12, hubs, "linear", target)
    assert result["ordered"] and result["slots"] is None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", help="JSON multigraph before one subdivision")
    parser.add_argument("--target", help="JSON simple graph after any subdivisions")
    args = parser.parse_args()
    if args.base and args.target:
        parser.error("choose one mode")
    if args.base or args.target:
        with open(args.base or args.target, encoding="utf-8") as f:
            graph = parse(json.load(f))
        print(json.dumps((base if args.base else target)(graph), indent=2))
    else:
        demo()
