"""Finite regression checks for Section 4. Python standard library only.

Generate the symbol graph independently of the counting formulas. Enumerate
ordered trees, active slots, roots of trace products and frame marks. For
small label patterns we allow even inconsistent sides, giving extra tests.
"""
from collections import Counter
from functools import lru_cache
from itertools import product, combinations
from math import ceil


@lru_cache(None)
def trees(d):
    return tuple((kids, slots) for kids in forests(d - 1)
                 for slots in product((0, 1), repeat=len(kids) + 1) if any(slots))


@lru_cache(None)
def forests(d):
    if d == 0:
        return ((),)
    return tuple((t,) + rest for a in range(1, d + 1)
                 for t in trees(a) for rest in forests(d - a))


def arity_sum(t):
    children, _ = t
    q = len(children)
    return (q if q >= 4 else 0) + sum(map(arity_sum, children))


def graph(forest, k, mode, marks):
    # 0 is the external pin whenever present.
    edges, chosen, connectors = [], [], []
    next_id = 1

    def fresh():
        nonlocal next_id
        n = next_id
        next_id += 1
        return n

    def add(t, x, y, rev=False, take=False):
        if take:
            chosen.append(len(edges))
        edges.append((x, y))
        kids, slots = t
        if rev:
            kids, slots = kids[::-1], slots[::-1]
        steps = []
        for i, active in enumerate(slots):
            if active:
                steps.append(None)
            if i < len(kids):
                steps.append(i)
        for j, step in enumerate(steps):
            z = y if j + 1 == len(steps) else fresh()
            if step is None:
                connectors.append((x, z))
            else:
                add(kids[step], x, z, rev, step % 2 == 1 and step + 1 < len(kids))
            x = z

    if mode == "tree":
        roots = [fresh() for _ in range(2 * k)]
        for i, x in enumerate(roots):
            add(forest[0], x, roots[(i + 1) % (2 * k)], i % 2 == 0, k > 1 and i % 2 == 0)
    else:
        paths = []
        for mark in marks:
            mid = 0 if mode == "pin" else fresh()
            if mark:
                edges.append((mid, 0))
            left = x = fresh()
            for j, t in enumerate(forest[::-1]):
                y = mid if j + 1 == len(forest) else fresh()
                add(t, x, y, True)
                x = y
            for t in forest:
                y = fresh()
                add(t, x, y)
                x = y
            paths.append((left, x))
        for i, (_, x) in enumerate(paths):
            connectors.append((x, paths[(i + 1) % k][0]))
    return next_id - 1, edges, connectors, chosen


def partitions(g, pin):
    # Restricted growth strings, with class 0 reserved for an optional pin.
    def visit(word, u):
        if len(word) == g + 1:
            yield word, u
            return
        for i in range(0 if pin else 1, u + 2):
            yield from visit(word + [i], max(i, u))
    yield from visit([0], 0)


def trace_cases(forest, k):
    if len(forest) == 1:
        yield "tree", ()
    yield "pin", (0,) * k
    for marks in product((0, 1), repeat=k):
        yield "frame", marks


def check(forest, d, k, mode, marks, stats):
    g, edges, slots, chosen = graph(forest, k, mode, marks)
    s, q = len(edges), len(chosen)
    assert s == 2 * k * d + sum(marks)
    assert g == len(slots) - (k if mode == "pin" else 0) and g <= 3 * s
    assert set(v for e in slots for v in e) - {0} == set(range(1, g + 1))
    assert len(set(v for i in chosen for v in edges[i]) - {0}) == 2 * q
    mult = Counter(frozenset(e) for e in edges)
    assert all(mult[frozenset(edges[i])] == 1 for i in chosen)
    assert q >= k * sum(map(arity_sum, forest)) / 2 + (k if mode == "tree" and k > 1 else 0)
    stats["graphs"] += 1
    stats["matched occurrences"] += q
    if g > 7 or s > 8:
        return
    for w, u in partitions(g, mode == "pin" or any(marks)):
        stats["patterns"] += 1
        pairs = [tuple(sorted((w[x], w[y]))) for x, y in edges]
        if any(x == y for x, y in pairs):
            continue
        counts = Counter(pairs)
        if min(counts.values()) < 2:
            continue
        stats["repeated patterns"] += 1
        assert g - u + int(mode == "tree") >= s - len(counts)
        if not q:
            continue
        deg = Counter(v for e in edges for v in e)
        thin = [i for i in chosen if max(deg[v] for v in edges[i]) * q <= 4 * s]
        assert 2 * len(thin) >= q
        witnesses = {i: next(j for j in range(s) if i != j and pairs[i] == pairs[j]) for i in thin}
        assert any(all(set(edges[witnesses[i]]).isdisjoint(edges[j])
                       for i in group for j in group if i != j)
                   for group in combinations(thin, ceil(q / 10)))


if __name__ == "__main__":
    assert __debug__, "Run Python with assertions enabled."
    totals = Counter()
    for degree in range(1, 6):
        for forest in forests(degree):
            for order in range(1, 4):
                for kind, marked in trace_cases(forest, order):
                    check(forest, degree, order, kind, marked, totals)
    for key, value in totals.items():
        print(f"{key}: {value}")
    print("All finite graph checks passed.")
