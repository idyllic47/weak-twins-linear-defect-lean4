"""Linear defect certificate for weak twins in layered permutations.

Use increasing layers, with every earlier layer above every later layer.
Aligned twin columns trace an increasing partial injection on layers after
equal pairs are compressed. Its components are paths, singletons and loops.
An edge multiplicity consumes that many positions from each endpoint.

Choose independent uniform ranks in range(Q), with capacities BASE**rank.
For each injection, split its components into disjoint groups. A loop always
loses a point. A short whole path can be full only when alternate capacities
sum equally, hence alternate rank multisets agree (no base-129 carry).
A long group can be full only if its interior has no strict rank peak.
The integer word-count recurrence below proves that each group of size s
passes its necessary condition with probability at most (2/9)**s.

Let K count failed groups. For a fixed injection the groups are independent.
With z=2**-1024 each factor E[z**failure] <= (2/9)**s+z <= (4/17)**s.
At most 4**m injections give E[sum z**K] <= (16/17)**m < z**(m/32768).
Some word therefore has K > m/32768 for every injection. Each failed group
contains a distinct unused position. first_good_word specifies a deterministic
finite construction using only rank comparisons and short-path histograms.

There is also an entirely hand-checkable version: take q=2**1024, base 3.
In any group of s<=255 vertices the chance of any repeated rank is at most
binom(s,2)/q <= 8**(-s). On a short whole path with distinct ranks even its
maximum alone exceeds the sum of its neighbours. On a long chunk conditioned
on distinctness, all s! relative orders are equiprobable. The 2**(s-1)
peak-free orders decrease to the minimum then increase (choose its left set).
For s>=128, s! >= 16**s: at 128 use factors 33..64 and 65..128, then induct.
Thus a long group passes with probability <= 2*8**(-s) <= (2/9)**s.
The same moment proof applies, with "has a repeated rank" as the short-path
pass condition. This variant proves a linear defect without the recurrence.

For n >= 6*A, A=BASE**(Q-1), take m=n//A-2, then append a final bottom
increasing layer to reach n. Its length is at least 2*A. It either pairs only
with itself, or participates in at most one nonloop edge (monotone injection
at its last vertex). That edge uses at most A columns. Removing its columns
leaves twin prefixes on the old layers. Padding preserves the defect, so
n-2*wt(n) > m/32768 >= n/(65536*A).
"""
from collections import Counter
from itertools import combinations, product
from math import comb, factorial
from random import Random

from search import bucket_candidate, optimum, quarter
import numpy as np


Q, BASE, L = 16384, 129, 128
A = BASE**(Q - 1)


def counts(q, limit):
    """Counts of words without an interior strict peak, including adjacent ties."""
    flat, rising = [1] * q, [0] * q
    yield q
    for _ in range(2, limit + 1):
        suffix, prefix = sum(flat), 0
        for i, (a, b) in enumerate(zip(flat, rising)):
            total = a + b
            suffix -= a
            flat[i] = suffix + total
            rising[i] = prefix
            prefix += total
        yield sum(flat) + sum(rising)


def peak_free(word):
    return all(not a < b > c for a, b, c in zip(word, word[1:], word[2:]))


def constants():
    for s, count in enumerate(counts(Q, 2 * L - 1), 1):
        if s >= L:
            assert count * 9**s <= (2 * Q)**s
        else:
            # h! / Q**h <= (1/16)**(2*h) for h <= 63.
            assert s // 2 * 256 <= Q
        assert (2**s * 2**1024 + 9**s) * 17**s <= 4**s * 9**s * 2**1024
    assert 2 * 16**32 < 17**32
    # Independent pencil-and-paper variant with q=2**1024 and base 3.
    # Distinct ranks with no interior peak decrease and then increase.
    assert factorial(128) >= 16**128
    for s in range(1, 2 * L):
        assert comb(s, 2) * 8**s <= 2**1024
        if s >= L:
            assert 2**(s-1) * 8**s <= factorial(s)
            assert 2 * 9**s <= 16**s
    for q in range(1, 5):
        for s, value in enumerate(counts(q, 7), 1):
            assert value == sum(peak_free(w) for w in product(range(q), repeat=s))


def supports(m):
    for k in range(m + 1):
        for src in combinations(range(m), k):
            for dst in combinations(range(m), k):
                yield dict(zip(src, dst))


def components(m, edges):
    """A loop is flagged separately from an isolated vertex."""
    incoming = set(edges.values())
    for v in range(m):
        if edges.get(v) == v:
            yield True, [v]
        elif v not in incoming:
            path = [v]
            while path[-1] in edges:
                path.append(edges[path[-1]])
            yield False, path


def groups(path):
    start = 0
    while len(path) - start >= 2 * L:
        yield path[start:start + L]
        start += L
    yield path[start:]


def failed_groups(word, parts):
    failed = 0
    for loop, path in parts:
        for chunk in groups(path):
            labels = [word[v] for v in chunk]
            if loop:
                failed += 1
            elif len(chunk) < L:
                failed += Counter(labels[::2]) != Counter(labels[1::2])
            else:
                failed += not peak_free(labels)
    return failed


def first_good_word(m):
    """Finite generator; exponential enumeration is intended only for small m."""
    if m < 1:
        raise ValueError("at least one layer required")
    # Every order type on m vertices uses at most min(m,Q) levels.
    for word in product(range(min(m, Q)), repeat=m):
        if all(32768 * failed_groups(word, components(m, edges)) > m
               for edges in supports(m)):
            return word
    raise AssertionError("counting theorem violated")


def support_optimum(capacities, parts):
    """Maximum multiplicity for one support, allowing zero on an edge.

    Saturate a path's first edge to min(endpoint capacities). Increasing its
    weight can displace at most the same weight on the second edge. Induct.
    """
    total = 0
    for loop, path in parts:
        left = capacities[path[0]]
        if loop:
            total += left // 2
        for v in path[1:]:
            used = min(left, capacities[v])
            total += used
            left = capacities[v] - used
    return total


def layered(sizes):
    high = sum(sizes)
    perm = []
    for size in sizes:
        perm.extend(range(high - size, high))
        high -= size
    return perm


def family_layers(n):
    """Compressed permutation at the prescribed length; large m is expensive."""
    if n < 6 * A:
        raise ValueError("the all-length theorem starts at 6*A")
    word = first_good_word(n // A - 2)
    old = [BASE**r for r in word]
    return old + [n - sum(old)]


def compositions(n):
    if n == 0:
        yield ()
    for size in range(1, n + 1):
        for tail in compositions(n - size):
            yield (size,) + tail


def check_exact(sizes):
    m = len(sizes)
    p = layered(sizes)
    best = max(support_optimum(sizes, components(m, edges)) for edges in supports(m))
    assert best == optimum(p)
    assert max(bucket_candidate(p), len(quarter(np.array(p, dtype=np.int64))[0])) <= best
    return best


def transfer(p):
    """Check the three-pair, two-head separation condition at every suffix cut."""
    n = len(p)
    low, high = [n] * (n + 1), [-1] * (n + 1)
    by_shape = {}
    for a, b, c in combinations(range(n), 3):
        shape = (p[a] < p[b], p[b] < p[c])
        mask = (1 << a) | (1 << b) | (1 << c)
        paths = by_shape.setdefault(shape, [])
        for other, head, end in paths:
            if mask & other:
                continue
            for cut in range(n + 1):
                if (end < cut) == (p[c] < cut):
                    low[cut] = min(low[cut], max(head, p[a]))
                    high[cut] = max(high[cut], min(head, p[a]))
        paths.append((mask, p[a], p[c]))
    return all(a < b for a, b in zip(low, high))


def run():
    constants()
    print("Peak-free recurrence: brute force q=1..4, s=1..7; exact inequalities q=16384, s=128..255: PASS")
    print("Short-path, group moment and union-bound constants: PASS")
    print("Independent factorial and collision bounds, q=2**1024: PASS")
    for n in range(1, 9):
        for sizes in compositions(n):
            check_exact(sizes)
    for sizes in [(7, 5, 3, 1), (1, 7, 3, 5, 1), (3, 1, 5, 9, 3), (1, 3, 9, 3, 1, 5)]:
        check_exact(sizes)
    print("Layer support optimum vs search.optimum: all 255 compositions of n=1..8 and 4 examples of n=16..22: PASS")
    for m in range(1, 8):
        word = first_good_word(m)
        sizes = [BASE**r for r in word]
        maximum = max(sizes)
        for edges in supports(m + 1):
            parts = list(components(m + 1, edges))
            full = sizes + [2 * maximum]
            w = support_optimum(full, parts)
            old_edges = {a: b for a, b in edges.items() if max(a, b) < m}
            old_w = support_optimum(sizes, components(m, old_edges))
            assert sum(full) - 2*w >= sum(sizes) - 2*old_w
        assert min(sum(sizes) - 2*support_optimum(sizes, components(m, e))
                   for e in supports(m)) * 32768 > m
    print("Deterministic rank-word generator and bottom-layer padding: all supports for m=1..7: PASS")
    for n in (6*A, 7*A-1, 7*A):
        sizes = family_layers(n)
        w = max(support_optimum(sizes, components(len(sizes), edges))
                for edges in supports(len(sizes)))
        assert sum(sizes) == n and (n-2*w) * 65536*A > n
    print("Prescribed-length construction: exact compressed optima at 6*A, 7*A-1, 7*A: PASS")
    rng = Random(508)
    for m in (127, 128, 255, 256, 4096):
        ranks = rng.choices(range(16), k=m)
        sizes = [BASE**r for r in ranks]
        for gap in (0, 1, 2, 3, 17, 63):
            edges = dict(zip(range(m-gap), range(gap, m)))
            parts = list(components(m, edges))
            assert sorted(v for _, path in parts for v in path) == list(range(m))
            for _, path in parts:
                assert all(L <= len(c) < 2*L or len(c) == len(path) < L for c in groups(path))
            assert failed_groups(ranks, parts) <= sum(sizes) - 2*support_optimum(sizes, parts)
    print("Group defect vs exact support capacity: 30 structured supports up to 4096 layers: PASS")
    for n in (10, 11):
        samples = [rng.sample(range(n), n) for _ in range(72)]
        samples += [layered((1, n-2, 1)), layered((n//2, n-n//2)), list(range(n))]
        passed = [transfer(p) for p in samples]
        assert all(not ok or optimum(p) >= 3 for p, ok in zip(samples, passed))
        print(f"Three-pair two-state transfer, B={n}: {sum(passed)}/{len(samples)} samples pass (finite only)")


if __name__ == "__main__":
    run()
