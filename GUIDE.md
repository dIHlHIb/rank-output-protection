# From one bypass to an optimal repair

## How to read the graph

Call the fixed circuit the front and the appended gates the suffix. On $n$ wires, the front returns zero-based rank $r$ on wire $r$. Use bit inputs with $n-r-1$ or $n-r$ ones. In a clean run these inputs finish sorted. After one omission there are at most two displaced bits. Pool the following observations over both weights and every choice of one omitted front gate.

1. If the answer is wrong, mark the other displaced wire. These marks form $A$.
2. If the answer is still correct but two other bits moved, draw an arc from the changed wire whose new bit disagrees with the answer to the other changed wire.
3. Count all marked wires and their direct out-neighbours, counting each wire once. This is $k$.

When all those wires are marked, look only at arcs between marked wires. An acyclic graph costs $k$. Compare each wire with $r$ in topological order. A cycle costs $k+1$. In general an unmarked neighbour can join the order or suppress a group of comparisons when its own bit changes. [Section 2](PROOF.md#2-the-criterion) gives the necessary and sufficient test.

For example, the nine-wire sorter below gives the chain $2\to5\to3$. Compare $(2,4),(4,5),(3,4)$ in that order. If the promise is broadened to allow an arbitrary exchange of sorted keys, all eight other wires are forced and the graph has a cycle. That repair takes nine gates.

| Fixed front | Shortest suffix | Combined gates | Wrong runs before | Wrong runs after |
|---|---:|---:|---:|---:|
| [N9L25D7](https://bertdobbelaere.github.io/sorting_networks.html#N9L25D7) | 3 | 28 | 365 / 13,312 | 0 / 14,848 |
| [N9L19D7](https://bertdobbelaere.github.io/median_networks.html#N9L19D7) | 8 | 27 | 448 / 10,240 | 0 / 14,336 |

Each denominator counts all 512 inputs times the choices of one omitted gate or none. The [earlier proof by dIHlHIb](https://github.com/dIHlHIb/bypass-tolerant-median-networks/blob/main/PROOF.md) gives these two optima and the $n$-gate interior arbitrary-exchange theorem. Its sorter suffix is the same. Its eight-gate median suffix differs from the one in [§4](PROOF.md#4-examples-that-separate-the-cases). The general graph criterion is the proposed contribution.

## Using the solver

To protect your own fixed network, pass the gates in execution order. Use Python integers (built-in `int`, excluding booleans) for all ranks, wire indices and wire counts, including in abstract tables. Gate $(i,j)$ requires $i<j$ and sends the smaller key to $i$.

```python
from repair import protect

front = [(0, 1), (2, 3), (1, 2), (0, 1), (1, 3)]
print(protect(4, 1, front))
# [(2, 3), (0, 1), (1, 2), (0, 1)]
```

`profile(n, r, front)` computes the marked set and arcs and rejects a front that fails the clean guarantee. Let $X$ be the clean words and $Y$ the words after exactly one omission. The [earlier update in §5](https://github.com/dIHlHIb/bypass-tolerant-median-networks/blob/main/PROOF.md#5-audit-of-the-shortest-suffix-search) allowed at most one omission in its second set. For the next gate $g$, the clean set becomes $g(X)$ and the set with exactly one omission becomes $g(Y)\cup X$, since omitting this gate requires a clean past. In the code $Y$ starts empty and records exactly one omission. Clean words are checked separately. `solve(n, r, A, E)` also accepts an abstract test table. It returns the suffix, the counted set and either the ordered blocks with guards or `None` for the extra-gate case.

## What the replay covers

The [single command in the README](README.md) verifies [SHA256SUMS](SHA256SUMS), runs the numerical checks and rebuilds the proofs. Run it from a writable copy with assertions enabled. A missing tool, changed file, failed test or proof error stops the run with a nonzero exit code.

The numerical checker simulates the two nine-wire examples, three four-wire fronts and a five-wire front. Separately it tries **every test table** for every rank on one through five wires. It enumerates the attainable Boolean output tables by length, merging equal vectors of wire functions. Bits of an integer index all single-exchange tests. Each comparison applies bitwise AND and OR. A suffix passing a set of tests also passes every subset, so taking minima over supersets gives the independent optimum for each requirement. Clean tests are automatic. Among 6,477 tables, 5,203 cost $k$ and 1,274 cost $k+1$. All computed minima and synthesized suffixes agree with this search.

## Proof checks

[The verifier](verify.py) builds all 13 modules from source, one worker at a time, with warnings as errors. It checks ten axiom reports against `propext`, `Classical.choice` and `Quot.sound`. It uses a fresh local `.check-*` directory and removes its objects and the empty directory on success.

| Result | What Lean checks |
|---|---|
| [Model](Model.lean) and [exactCost](Exact.lean) | Exact optimality for any admissible binary test table. Both alternatives include existence and a lower bound for every legal suffix. |
| [lower](Cone.lean), [necessary](Necessary.lean) | Backward tracing, relevant inputs and the order forced at equality. [Trace](Trace.lean) stores local changes along the centre path. |
| [sufficient](Schedule.lean), [fallback](Exact.lean) | [Reductions](Reduce.lean), [blocks](Blocks.lean), ordered synthesis and the [majority construction](Vote.lean). |
| [fixedFront](Front.lean) | For a legal front correct on the [two layers](Slices.lean), the [derived table](Boundary.lean) gives the exact minimum against one omission anywhere. |
| [interior](Complete.lean) | On the complete single-exchange table every interior rank costs exactly $n$. |

Lean represents a word by a function on natural indices. All legal gates touch indices below $n$. The initial sorted words have a fixed continuation beyond $n$ and none of the allowed input changes modifies it. `Critical` generates the two layers from those words by changing one bit at a time between layers. The incidence argument in [§1](PROOF.md#1-model-and-reduction-to-two-weights) identifies this set with the ordinary weight classes. `Order` numbers times backwards, so a smaller number acts later. Its bounds and arc conditions are the ordered partition test with possible empty times. Each inactive counted wire has a mandatory predecessor, fixing its time and opposite side. Conversely a partition assigns these times directly.

The connectivity interpretation, reduction from other weights and ordered keys, and the identification of unrestricted exchanges with the complete table are written proofs. The Python implementation, graph search by contraction, finite tables and catalogued circuit runs are separate checks.

## Limits

The model allows only ascending two-input comparisons on the original wires with a fixed answer wire. A bypass is an identity operation. The result gives no guarantee for forced swaps or multiple faults, and no estimate of area or physical reliability. Global redesign might improve on 27. The table can take exponential time to extract, and the solver can try exponentially many assignments to unmarked neighbours. Priority remains uncertain.
