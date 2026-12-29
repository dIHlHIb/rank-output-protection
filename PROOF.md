# Exact cost of protecting one rank after a fixed comparator network

**AI generated this manuscript, proof and software. No human has reviewed them.**

A median circuit already in use may admit only appended comparisons. Repeating part of the circuit can help, but it gives little indication of where to stop. We determine the exact minimum number to append from the failure patterns of the front. The gap between a simple lower bound and the optimum is at most one gate. We give a graph test for that last gate, including when the front computes only one rank.

## 1. Model and reduction to two weights

Number the original $n$ wires from $0$. A comparator $(a,b)$ with $a<b$ replaces the two keys by their minimum on $a$ and maximum on $b$. Gates run in a fixed sequence. There is no copying, additional storage or free permutation. Keys lie in a totally ordered set with at least two values, and ties are allowed. Fix $0\le r<n$. The given front returns the key of zero-based rank $r$ on wire $r$ on **every** input when intact. We minimize the length of an appended sequence on the same wires that keeps this guarantee if **at most one** comparator in the entire circuit is bypassed, passing its inputs straight through.

Write $b=n-1-r$. It suffices to check binary inputs of weights $b$ and $b+1$, demanding centre bits 0 and 1 respectively. Indeed every fixed bypass pattern is monotone. Extend a lower weight to $b$ or reduce a higher weight to $b+1$ coordinatewise. For general keys the map $x\mapsto [x>t]$ commutes with every gate, bypass and order statistic. A wrong key would be distinguished from the right one by taking the smaller as threshold.

**Clean front.** Knuth, *The Art of Computer Programming*, vol. 3, 2nd ed., §5.3.4, exercise 17 (pp. 238, 668), equates the minimum gate count for selecting the $t$th largest key with the minimum for sorting every binary word of weight $t-1$ or $t$. Here $t=n-r$. We give a direct argument for the fixed front. On these two weights the front actually sorts every bit. For adjacent inputs in the two layers, one obtained by setting a single zero to one, their outputs are ordered coordinatewise and differ in weight by one. The centre changes, so all other outputs coincide. The incidence graph of the layers is connected. Two $b$-subsets differing by an exchange have a common $(b+1)$-superset, exchanges connect all $b$-subsets, and every $(b+1)$-subset has a neighbour below. Thus the noncentral bits are fixed. Sorted inputs are fixed points and give those bits. This also covers $b=0,n-1$. Every suffix, even with a bypass, preserves these clean outputs.

**One front bypass.** We apply the Hamming-distance argument of Yao and Yao (1979 report, §3, Lemmas 2–4, linked in §5) to the two weights sorted by the front. Comparing intact and faulty binary runs, the first difference has Hamming distance at most two. Sorting a pair cannot increase distance, since the new pair distance is the absolute difference of the two pair weights. The outputs have equal weight, so they agree or differ by a single exchange. This assertion is made separately at each threshold. For numerical keys there need not be a single exchange accounting for all thresholds.

Call a wire left or right according as it is below or above $r$. Give each noncentral wire $i$ a sign $s_i$, equal to 1 on the left and 0 on the right. In the clean word $B(c)$ the centre is $c$ and all other bits are $1-s_i$. A change at $i$ flips this bit to $s_i$. Record the following tests, taking a union over all inputs at the two weights and omissions in the front.

| Boundary word | Centre on arrival | Required answer | Record |
|---|---|---|---|
| Unchanged | $c$ | $c$ | Always required |
| Change at $i$ only, outside the centre | $1-s_i$ | $s_i$ | Put $i$ in $A$ |
| Changes at opposite sides $i,j$ | $1-s_i=s_j$ | $s_j$ | Put $i\to j$ in $E$ |

For the second row the word was obtained from the clean word of centre $s_i$ by exchanging $i$ with the centre. In the last row the centre is correct. There can be arcs in both directions on one pair. Write $N(X)=\{j:\exists i\in X,\ i\to j\}$ and set

$$
C=A\cup N(A),\qquad k=|C|.
$$

Only the suffix with working gates has to meet these tests. A bypass in the suffix occurs on a clean word. Thus the original problem and the test problem have identical optimum. The result below works for **any** such test table, even one given directly without a realizing front.

## 2. The criterion

Try a set $S$ with $A\subseteq S\subseteq C$. We call its members active. Require $N(S)\subseteq C$. Seek an ordered partition of $S$ into nonempty blocks, each on one side, with the following properties.

1. Every arc between active vertices goes from a strictly earlier block to a later block.
2. For each $j\in C\setminus S$, all its active predecessors belong to the same block. Attach $j$ to that block as a guard.

Such a $j$ always has an active predecessor by the definition of $C$. Its side is opposite to the block. An empty partition is allowed when $S$ is empty.

**Theorem.** The minimum number of appended comparators is $k$ if any choice passes the criterion, and $k+1$ otherwise.

For each $S$, identify the active predecessors of each guard, taking transitive closure of these identifications. Each class is on one side. Keep every active-to-active arc between the resulting classes. An order exists exactly when this directed graph is acyclic. Necessity follows from strict precedence. For sufficiency, repeatedly remove a class with no incoming arc, which exists in every nonempty finite acyclic graph by following predecessors. Use one block per class. This takes at most $2^{|C\setminus A|}$ trials with polynomial work per trial on the table. Obtaining the table by direct simulation can itself take exponential time in $n$.

### Lower bound and necessity at equality

Each $i\in A$ matters to the output by comparing its singleton test with $B(1-s_i)$. Each $j\in N(A)$ matters by comparing a predecessor's singleton test with the corresponding arc test. The two clean words force dependence on the centre. These are pairs differing at just the indicated input to the suffix.

Trace the output backwards through the suffix. Start with wire $r$ marked. A gate with neither end marked does nothing. If either end is marked, mark both. The final marked set contains all inputs on which the output depends, and each gate adds at most one wire. Hence at least $k$ gates are needed.

At equality every gate adds exactly one wire and the final set is precisely $C\cup\{r\}$. In particular, when expanding the output as a formula, each step replaces one current leaf by the AND or OR of that leaf and a fresh wire. The formula uses each of those inputs once. Follow the path from the centre leaf to the root. The other child at each step is a formula on its own disjoint set of noncentral wires. These sets partition $C$.

With no changes, every such child must be neutral (0 at OR, 1 at AND). Otherwise the answer would be independent of the centre, contradicting the two clean tests. Flip just one noncentral bit $i$, even if its singleton was never tested. Call it active if the corresponding child becomes nonneutral. In that case the output becomes the constant $s_i$ for either centre input. Indeed the formula is monotone, so a left flip can only turn on an OR and a right flip can only force an AND to zero. Consequently all active wires of one child are on the same side. Every member of $A$ is active.

Now take an arc $i\to j$ with $i$ active. If $j$ were outside $C$, or if it acted in a different child without changing that child's value, the output on the arc test would still be $s_i$. If $j$ is active it lies in a different child by its opposite sign, and must act **later** along the path to override $i$. Otherwise it must belong to the child containing $i$. In particular all active predecessors of any inactive $j$ belong to that same child. This proves the criterion by reading the nonempty active groups in path order. No hypothesis about the behaviour on untested singletons was imposed.

### Construction at equality

For a left block, reduce its active wires to their maximum and its guards, if any, to their minimum. Compare the two results, keeping the minimum on the left. With no guards just keep the left result. Compare it with the centre to put the maximum at the centre. Thus a changed active bit writes 1 unless a guard has changed. For a right block, interchange left and right and maximum and minimum. It writes 0 if triggered and unguarded. Each reduction to a maximum uses the largest index in its group, and each minimum the smallest. All gates are ascending. A block with $p$ active wires and $q$ guards takes $p+q$ comparisons, including its centre comparison. The groups are disjoint outside the centre.

Execute in the prescribed order. Clean words are fixed and every required singleton acts. On $i\to j$, if $i$ is inactive the only possible active change writes the desired $s_j$. If $i$ is active and $j$ guards it, the block is suppressed. If both are active, $j$ writes last. All tests pass at cost $k$.

### One extra gate always suffices

Use just $A$ as active. Make one block per nonempty side, assigning every wire in $C\setminus A$ as a guard to the opposite block. With at most one side active the criterion already holds. Otherwise prepare both block results as above, stopping before the comparisons with the centre. This costs $k-2$. Call the left result $L$ and the right result $R$. Take the median of $L,c,R$ at the centre with three gates, comparing left–centre, centre–right, left–centre. The last gate leaves the middle of the three on the centre wire.

With no changes $(L,R)=(0,1)$, and a required singleton makes both equal to its sign. On an arc from a vertex in $A$ to a guard, the guard suppresses the change. On an arc between vertices in $A$, $(L,R)=(1,0)$, so the median preserves the centre. On an arc whose source is outside $A$, only the target can trigger a block, and its sign already equals the centre. These cases prove the bound and the theorem.

## 3. Consequences

If $C=A$, the test reduces to acyclicity on $A$. A topological order of individual comparisons with the centre suffices. A directed cycle within $A$ costs exactly one extra comparison, whatever its length.

For **one arbitrary exchange of sorted data**, demand the correct interior rank from a working circuit. At weight $b$ the correct answer is 0, so we get the right-hand singletons and all left-to-right arcs. At weight $b+1$ the correct answer is 1, giving the left-hand singletons and all right-to-left arcs. Their union is the complete table. Thus $k=n-1$ and a two-cycle forces $n$ gates. For an endpoint the answer is $n-1$. This use of the two weights is valid because with the exchanged *positions fixed*, increasing the weight of the sorted bit input gives a coordinatewise increasing sequence, also after the exchange. The same threshold argument applies. The attaining interior circuit also works after an exchange of data initially partitioned about the correct centre value $v$. If the swap misses the centre, then $L,R$ straddle $v$ in one order or the other. If it meets the centre, one reduction recovers $v$ and the other result lies across $v$ from the new centre.

Thus $n$ is a bound for an unrestricted exchange. Applying that lower bound to every fixed front would assume the relevant tests are reachable. The distinction is measurable even at nine wires.


## 4. Examples that separate the cases

In this section $ij$ abbreviates the gate $(i,j)$, and all wire numbers have one digit.

* At $n=4,r=1$, the front $01,23,12,01,13$ has $A=\{0,2,3\}$ and arcs $0\to2,0\to3,2\to0$. The cycle costs an extra gate. Append $23,01,12,01$. Duplicating the final gate of the **front** removes 3 from $A$ while retaining the arcs. Then $C$ still has size three, the cycle persists, and $03,01,12,01$ works.
* At the same rank the front $01,02,23,12,01,01$ has $A=\{2,3\}$ and arcs $2\to0,3\to0$. Two gates cannot work, since bit 0 matters as well. A single block with guard 0 gives $23,02,12$.
* To see why the choice of $S$ matters, take an abstract table with $r=2$, $A=\{0,1,3\}$ and arcs $0\to3,3\to1,0\to4,1\to4$. Leaving 4 inactive would tie 0 and 1 despite the strict path between them. Activating 4 gives the order $0,3,1,4$. Now add $4\to0$. Activation creates a cycle and the guard still fails, so five gates are needed, even though the graph on $A$ is acyclic. These last two tables need no assumption of realizability by a front.
* The need to activate an unmarked neighbour also occurs for a real front. At $n=5,r=2$, take $01,12,13,01,13,34,23,12,12$. The marks are $A=\{0,3,4\}$. The arcs are $3\to0\to4$, $3\to1$ and $4\to1$. Using wire 1 as a guard would tie 3 and 4 in spite of the path from 3 to 4. Activate 1 instead. The order $3,0,4,1$ gives $23,02,24,12$, attaining $k=4$.

### Two catalogued fronts on nine wires

For [N9L25D7](https://bertdobbelaere.github.io/sorting_networks.html#N9L25D7), $r=4$, the forced wires are $2,3,5$ and the arcs are $2\to5\to3$. For [N9L19D7](https://bertdobbelaere.github.io/median_networks.html#N9L19D7), the forced wires are all eight noncentral wires. The out-neighbours are

| Source | Destinations |
|---|---|
| 0, 1 | 5, 6 for each |
| 5 | 2, 3 |
| 6, 7, 8 | 3 for each |
| 2, 3 | none |

Thus $A=C$ in each case. Both are acyclic. For the sorter compare with the centre in order $2,5,3$. For the median front use $0,1,5,2,6,7,8,3$. Always sort the two indices of each gate. These are optimal suffixes. The combined sizes are 28 and 27. The [earlier circuits](https://github.com/dIHlHIb/bypass-tolerant-median-networks/blob/main/networks.json) attain both minima with the same sorter suffix and a different median suffix. The criterion explains them by the same rule as the four-wire examples.

## 5. Credit and scope

* [Yao and Yao](https://doi.org/10.1137/0214009) (1985 abstract, see also §3, Theorem 1 of the 1979 report) obtained an overhead of $f(2n-3)$ sufficient to protect sorting against $f$ passive faults for $n\ge 2$. Their [technical report, §4, Theorem 2](https://ftpmirror.your.org/pub/misc/bitsavers/pdf/stanford/Stanford_CS_TR_Collection_2025-12-12/OCR/CS-TR-79-721-ocr.pdf) gives the exact total size $(f+1)(n-1)$ for minimum finding, already using mandatory comparator endpoints. [Schimmler and Starke](https://doi.org/10.1137/0218078) give a correction unit for a sorter, and [Piotrów](https://doi.org/10.1137/S0097539799354308) gives a depth-optimal construction in asymptotic order for multiple faults. Comparison with the latter two works is based on their abstracts.
* [Kik, Kutyłowski and Piotrów](https://cs.pwr.edu.pl/kutylowski/articles/correction.pdf) study correcting changed entries. [Stachowiak, §§1–3](https://plouffe.fr/OEIS/archive_in_pdf/lcor.pdf) treats disturbed inputs including exchanges, the binary reduction and depth lower bounds for correction. These full-output results motivate the test model. [Oliveira, Proposition 8](https://arxiv.org/pdf/2612.27521v1#page=4) gives the corresponding clean partition property for medians. [Ma, Theorem 3.1.2](https://studylib.net/doc/11113246/fault-tolerant--sorting--networks-yuan--ma) gives a median circuit of asymptotically optimal size under probabilistic passive faults. Ma’s Lemma 3.4.1 transfers sufficiently strong probability guarantees to worst-case tolerance. This concerns design of the whole circuit. [He and Parhami, Fig. 4](https://web.ece.ucsb.edu/~parhami/pubs_folder/parh26-reliable-voters-using-comparators-paper.pdf) measure voter reliability under two fault actions.
* In [*Repairing one rank with compare–exchange gates*](https://github.com/dIHlHIb/bypass-tolerant-median-networks/blob/main/PROOF.md), dIHlHIb proves (Theorems 1 and 2) the interior arbitrary-swap cost $n$ and the two minima 3 and 8. Sections 1–3 give the singleton counting argument and the median construction for partitioned data. Sections 4–5 use the two critical weights for these fronts and describe the clean and faulty image update. Here we extend the count to direct out-neighbours and characterize equality for arbitrary tables. The two fronts come from Bert Dobbelaere’s public catalogues linked above. See [the attribution and licence](NOTICE.md).

The result proposed here is the exact support bound, equality test and matching construction for an arbitrary fixed front via the two-weight table. No priority claim is made for standard binary reductions, read-once formulas, the single-swap cost or the two numerical benchmarks. A search of the earlier work cited above did not locate the general criterion. Literature coverage is incomplete.

This does not optimize over fronts. In particular 27 is only an upper bound if the whole circuit may be redesigned. There is no guarantee for two omissions, arbitrary forced exchanges, or adaptive comparisons. Allowing a choice between bypass and forced exchange at the last gate touching the output would already defeat exactness on distinct keys. The model counts comparators and gives no physical timing, area or reliability estimate.
