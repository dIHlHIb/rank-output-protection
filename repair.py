"""Shortest ascending suffix for one rank under one bypass. Python 3.10+.

AI generated. No human review. See PROOF.md. Wire i is bit i of an integer.
"""
from itertools import combinations


def gate(word, pair):
    i, j = pair
    if (word >> i) & 1 and not ((word >> j) & 1):
        return word ^ (1 << i) ^ (1 << j)
    return word


def run(word, gates, skip=-1):
    for t, g in enumerate(gates):
        if t != skip:
            word = gate(word, g)
    return word


def clean(n, r, centre):
    return (1 << n) - (1 << (r + 1 - int(centre)))


def _index(x):
    # Check before building sets, where 1.0 and True can alias wire 1.
    if type(x) is not int:
        raise ValueError("wire counts, ranks and wire indices must be integers")
    return x


def _rank(n, r):
    if not 0 <= _index(r) < _index(n):
        raise ValueError("rank out of range")


def profile(n, r, front):
    """Return A and E. Verify the clean rank guarantee on the two slices."""
    _rank(n, r)
    front = [(_index(i), _index(j)) for i, j in front]
    if not all(0 <= i < j < n for i, j in front):
        raise ValueError("invalid gate")
    A, E = set(), set()
    for c in (0, 1):
        target = clean(n, r, c)
        intact = {sum(1 << i for i in ones)
                  for ones in combinations(range(n), n - r - 1 + c)}
        faulty = set()
        for g in front:
            faulty = intact | {gate(x, g) for x in faulty}
            intact = {gate(x, g) for x in intact}
        if intact != {target}:
            raise ValueError("front fails the clean rank guarantee")
        for x in faulty - intact:
            i = (x & ~target).bit_length() - 1
            j = (target & ~x).bit_length() - 1
            assert i <= r <= j and x ^ target == (1 << i) | (1 << j)
            if r in (i, j):
                A.add(i + j - r)
            else:
                E.add((j, i) if c else (i, j))
    return A, E


def blocks(S, C, E):
    """Contract active predecessors of each guard. Return None on failure."""
    if any(i in S and j not in C for i, j in E):
        return None
    # Store the current representative for every active vertex.
    rep = {i: i for i in S}
    guards = {}
    for j in sorted(C - S):
        pred = {i for i, t in E if t == j and i in S}
        old = {rep[i] for i in pred}
        first = min(old)
        guards[j] = min(pred)
        rep = {v: first if a in old else a for v, a in rep.items()}
    arcs = {(rep[i], rep[j]) for i, j in E if i in S and j in S}
    remain = set(rep.values())
    order = []
    while remain:
        ready = remain - {b for a, b in arcs if a in remain}
        if not ready:
            return None
        a = min(ready)
        remain.remove(a)
        order.append(({i for i in S if rep[i] == a},
                      {j for j, i in guards.items() if rep[i] == a}))
    return order


def solve(n, r, A, E):
    """Return (minimum suffix as a list, C, ordered blocks or None for k+1)."""
    _rank(n, r)
    A = {_index(i) for i in A}
    E = {(_index(i), _index(j)) for i, j in E}
    if (any(not 0 <= i < n or i == r for i in A)
            or any(not 0 <= min(i, j) < r < max(i, j) < n for i, j in E)):
        raise ValueError("invalid test table")
    C = A | {j for i, j in E if i in A}
    suffix = []

    def compare(i, j):
        assert i != j
        suffix.append((min(i, j), max(i, j)))

    def prepare(active, guards):
        left = min(active) < r
        assert all((i < r) == left for i in active)
        assert all((j < r) != left for j in guards)
        w = max(active) if left else min(active)
        for i in sorted(active - {w}):
            compare(i, w)
        if guards:
            g = min(guards) if left else max(guards)
            for j in sorted(guards - {g}):
                compare(j, g)
            compare(w, g)
        return w

    for size in range(len(C - A) + 1):
        for extra in combinations(sorted(C - A), size):
            order = blocks(A | set(extra), C, E)
            if order is not None:
                for group, guards in order:
                    compare(prepare(group, guards), r)
                assert len(suffix) == len(C)
                return suffix, C, order
    left = prepare({i for i in A if i < r}, {j for j in C - A if j > r})
    right = prepare({i for i in A if i > r}, {j for j in C - A if j < r})
    for i in (left, right, left):
        compare(i, r)
    assert len(suffix) == len(C) + 1
    return suffix, C, None


def protect(n, r, front):
    """Return an optimal suffix. The input front must be a sequence."""
    return solve(n, r, *profile(n, r, front))[0]
