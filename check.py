"""Independent exhaustive checks of the theorem and the implementation.

AI generated. No human review. Run with Python 3.10 or newer and assertions on.
"""
from itertools import combinations
from pathlib import Path
import json
import sys
from time import monotonic

sys.dont_write_bytecode = True
from repair import profile, protect, solve
import verify


def simulate(n, x, net, skip=-1):
    bits = [(x >> i) & 1 for i in range(n)]
    for t, (u, v) in enumerate(net):
        assert 0 <= u < v < n
        if t != skip:
            bits[u], bits[v] = sorted((bits[u], bits[v]))
    return sum(a << i for i, a in enumerate(bits))


def table(n, r):
    """Generate tests by exchanging positions of sorted words."""
    wires = range(n)
    for c in (0, 1):
        base = sum(1 << i for i in wires if i > r or i == r and c)
        for i in range(r + 1 - c):
            for j in range(r + 1 - c, n):
                x = base ^ (1 << i) ^ (1 << j)
                label = (i + j - r if r in (i, j)
                         else (j, i) if c else (i, j))
                yield label, x, c


def all_costs(n, r, tests):
    """Enumerate all possible suffix truth tables using bit-parallel AND/OR.
    Merge only nodes with exactly equal wire functions on every test.
    """
    m = len(tests)
    goal = sum(c << t for t, (_, x, c) in enumerate(tests))
    start = tuple(sum(((x >> i) & 1) << t for t, (_, x, _) in enumerate(tests))
                  for i in range(n))
    pairs = list(combinations(range(n), 2))
    full = (1 << m) - 1
    cost = [n + 1] * (1 << m)
    layer = seen = {start}
    for d in range(n + 1):
        for v in layer:
            passed = full ^ (v[r] ^ goal)
            cost[passed] = min(cost[passed], d)
        if cost[full] <= n or d == n:
            break
        nxt = set()
        for v in layer:
            for i, j in pairs:
                w = list(v)
                w[i], w[j] = v[i] & v[j], v[i] | v[j]
                nxt.add(tuple(w))
        layer = nxt - seen
        seen = seen | layer
    # Take the least cost among all supersets of each requirement.
    for t in range(m):
        for mask in range(1 << m):
            cost[mask] = min(cost[mask], cost[mask | (1 << t)])
    return cost


def small():
    counts = [0, 0]
    for n in range(1, 6):
        for r in range(n):
            tests = list(table(n, r))
            costs = all_costs(n, r, tests)
            for mask, optimum in enumerate(costs):
                chosen = [v for t, v in enumerate(tests) if (mask >> t) & 1]
                A = {i for i, _, _ in chosen if isinstance(i, int)}
                E = {e for e, _, _ in chosen if isinstance(e, tuple)}
                net, C, order = solve(n, r, A, E)
                assert optimum == len(net) == len(C) + int(order is None)
                for _, x, c in chosen:
                    assert (simulate(n, x, net) >> r) & 1 == c
                counts[order is None] += 1
    assert counts == [5203, 1274]
    print("Tables through five wires, k and k+1:", counts, "total", sum(counts))
    # Mandatory vertices alone do not decide the cost.
    A = {0, 1, 3}
    E = {(0, 3), (3, 1), (0, 4), (1, 4)}
    gates, C, order = solve(5, 2, A, E)
    assert len(gates) == len(C) == 4 and all(not guards for _, guards in order)
    assert len(solve(5, 2, A, E | {(4, 0)})[0]) == 5


def regressions():
    for function, args in [
        (solve, (3, 1, {0.5}, set())),
        (solve, (3, 1, [0, 0.0], set())),
        (solve, (3, 1, {0}, {(0, 2.0)})),
        (solve, (3.0, 1, set(), set())),
        (solve, (3, True, set(), set())),
        (profile, (2, 0.0, [(0, 1)])),
        (profile, (2, 0, [(0, 1.0)])),
        (protect, (2, 0, [])),  # not a clean front
    ]:
        try:
            function(*args)
        except ValueError:
            continue
        raise AssertionError(f"{function.__name__} accepted {args}")

    # The two weights give different halves of the complete exchange table.
    tests = list(table(3, 1))
    assert {e for e, _, c in tests if c == 0} == {2, (0, 2)}
    assert {e for e, _, c in tests if c == 1} == {0, (2, 0)}
    cycle = {(0, 2), (2, 0)}
    assert solve(3, 1, set(), cycle)[0] == []
    assert len(solve(3, 1, {0, 2}, cycle)[0]) == 3

    # A real front requires activating an unmarked neighbour to attain k.
    front = [(0, 1), (1, 2), (1, 3), (0, 1), (1, 3),
             (3, 4), (2, 3), (1, 2), (1, 2)]
    assert profile(5, 2, front) == ({0, 3, 4}, {(3, 0), (0, 4), (3, 1), (4, 1)})
    net = protect(5, 2, front)
    assert net == [(2, 3), (0, 2), (2, 4), (1, 2)]
    assert counts(5, 2, front + net) == (0, 448)
    print("Input checks, two weight classes and five-wire example passed")


def counts(n, r, full):
    cases = wrong = 0
    for x in range(1 << n):
        for skip in range(-1, len(full)):
            y = simulate(n, x, full, skip)
            wrong += ((y >> r) & 1) != (x.bit_count() >= n - r)
            cases += 1
    return wrong, cases


def examples():
    fronts = json.loads(Path(__file__).with_name("fronts.json").read_text())
    examples = [(name, 9, 4, f) for name, f in fronts.items()]
    examples.extend([
        ("cycle", 4, 1, [(0, 1), (2, 3), (1, 2), (0, 1), (1, 3)]),
        ("shared guard", 4, 1, [(0, 1), (0, 2), (2, 3), (1, 2), (0, 1), (0, 1)]),
        ("cycle and guard", 4, 1, [(0, 1), (2, 3), (1, 2), (0, 1), (1, 3), (1, 3)]),
    ])
    expected = {
        "N9L25D7": ({2, 3, 5}, {(2, 5), (5, 3)}, 3, 365, 14848),
        "N9L19D7": ({0, 1, 2, 3, 5, 6, 7, 8},
                     {(0, 5), (0, 6), (1, 5), (1, 6), (5, 2), (5, 3),
                      (6, 3), (7, 3), (8, 3)}, 8, 448, 14336),
        "cycle": ({0, 2, 3}, {(0, 2), (0, 3), (2, 0)}, 4, 10, 160),
        "shared guard": ({2, 3}, {(2, 0), (3, 0)}, 3, 12, 160),
        "cycle and guard": ({0, 2}, {(0, 2), (0, 3), (2, 0)}, 4, 9, 176),
    }
    assert set(expected) == {case[0] for case in examples}
    for name, n, r, front in examples:
        A, E = profile(n, r, front)
        net, C, order = solve(n, r, A, E)
        # Reconstruct the table independently from literal runs.
        known = {x: label for label, x, c in table(n, r)}
        reached = {simulate(n, x, front, skip)
                   for x in range(1 << n) if x.bit_count() in (n - r - 1, n - r)
                   for skip in range(-1, len(front))}
        assert {known[y] for y in reached if y in known} == A | E
        assert len(reached) == len(A) + len(E) + 2
        before = counts(n, r, front)
        after = counts(n, r, front + net)
        assert after[0] == 0
        assert (A, E, len(net), before[0], after[1]) == expected[name]
        print(name, "A", sorted(A), "E", sorted(E))
        print(" k", len(C), "suffix", net, "errors/trials", before, after)


if __name__ == "__main__":
    start = monotonic()
    if not __debug__:
        raise SystemExit("enable assertions")
    verify.sources()
    regressions()
    small()
    examples()
    verify.proofs()
    print(f"PASS  rank-output-protection  {monotonic() - start:.2f} s")
