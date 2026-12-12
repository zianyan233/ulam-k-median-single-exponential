# Single-Exponential Algorithms for Ulam k-Median

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25135874.svg)](https://doi.org/10.5281/zenodo.25135874)

**Yuanhongde Wang** · December 2026 · [Preprint (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Reference solver](verification/median.py) · [Lean declarations](lean/Audit.lean)

The input is a multiset of permutations on one alphabet. Choose exactly $k$ **distinct** permutations, not necessarily input rows. Minimize the **sum** of the Ulam distances from the rows to their nearest centers, counting all repeated rows. The decision budget is $d$ and the input length is $L$.

For $d>0$ and $k\ge 0$ the decision time is

$$2^{O(d)}(1+k/d)^d L^{O(1)}.$$

This is single-exponential in $k+d$, and in $d$ alone when $k=O(d)$. For one median even on four input rows, a $2^{o(d)} L^{O(1)}$ algorithm would contradict the Exponential Time Hypothesis, by the reduction cited below. Zero budget is elementary.

The target is the **median runtime question** of [Bai, Fomin, Golovach, More and Wietheger, ICALP 2026, paper 19, §5, p. 19:21](https://doi.org/10.4230/LIPIcs.ICALP.2026.19), with their definition in §1.1. This is not the maximum-distance k-Center objective, addressed separately in [Kripner et al.](https://hexagonmath.org/2611.00055v1). It is not an algorithm fixed-parameter tractable in $d$ alone for unbounded $k$.

## Why the search is bounded

1. For one median, delete individual row–letter occurrences until the union of **all** surviving within-row precedences is acyclic. A topological ordering of the whole alphabet is then a median within budget.
2. If at most half the original rows still contain a given letter, freeze or delete one undecided copy. The frozen copies can be charged to earlier deletions. Otherwise every active letter occupies a strict majority, so a shortest cycle is supported by the frozen set plus at most six undecided occurrences. Branch on deleting one of these. Depth is at most $2d$.
3. For several medians, at most $d$ distinct input types are absent from a solution. Guess those types only, keep the others as centers, and use subset dynamic programming for the remainder, retaining all multiplicities. The final union can be padded to exactly $k$ if $k\le n!$.

## Run an instance

Use Python 3.10 or newer, standard library only. Each row permutes the integers from 0 through $n-1$. If there are no rows, specify `n` explicitly unless it is zero.

```sh
printf '%s\n' '{"rows":[[0,1],[1,0]],"k":1,"budget":1}' | python3 -B verification/median.py
# [[1, 0]]
```

The answer is a feasible list of exactly $k$ distinct permutations or `null`. The solver reconstructs the centers, not just a decision bit. Printing a very large padded answer incurs its output cost. The solver stops at a feasible solution; it does not optimize below the budget. During one-cluster cost searches with $u$ distinct types it starts at budget $u-1$, since at most one type can have zero cost.

## Reproduce

Check the source manifest before building. Lean uses the published 4.33.1 toolchain, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, and the included Lake manifest. The first build may need network access for the pinned packages and dependency cache. No precompiled project files are included.

```sh
sha256sum -c SHA256SUMS
(cd lean && lake exe cache get && lake build UlamMedian)
bash verification/lean.sh
bash verification/python.sh
```

- [Lean replay log](verification/lean-output.txt): eight proof modules plus an audit module, 70 theorem probes. The replay treats warnings as errors and rejects dependencies outside `propext`, `Classical.choice`, and `Quot.sound`.
- [Full k solver](verification/summary.json): 20,686 budget decisions across 11,695 profile/k tasks and 3,411 profile representatives. Ground truth enumerates **all** size-k sets of permutations and compares literal common subsequences. In 49 multi-center tasks restricting centers to input types is strictly worse.
- [Independent one-median test](verification/independent.json): 49,423 budget decisions on 10,792 profile representatives, 3,821,632 search states; 461 six-way nodes and three all-frozen cycles. It uses a separate implementation and a literal longest-common-subsequence oracle.
- [Independent grouping test](verification/grouping.json): 1,078,272 decisions on 13,824 cost-table/multiplicity profiles, allowing unused or non-input centers. This isolates the set-of-centers step from the Ulam geometry.

The Python replay requires exact agreement with all three recorded outputs. The representative tests use row order and, in selected suites, alphabet relabeling to reduce duplication. Their dimensions and row limits are in the logs. No finite experiment establishes the asymptotic result.

## Paper-to-proof map

All named Lean declarations live under `Ulam`.

| Statement | Formal component |
| --- | --- |
| Surviving common suborders, deleted symbols and acyclicity | [Orders](lean/Orders.lean): `median_iff`, `ok_iff_acyclic` |
| Six-occurrence obstruction | [Segments](lean/Segments.lean): `blocker` via compression through inactive vertices, an alternative to the shortest-cycle proof |
| Freeze charge and search depth | [Charge](lean/Charge.lean): `Valid.charge`; [Plans](lean/Plans.lean): `Plan.build`, `Plan.correct`, `single`, `single_correct` |
| Nearest centers, repeated rows, base case, one-cluster calls | [Cohorts](lean/Cohorts.lean): `median_iff_served`, `ledger_zero`, `one_plan` |
| Slot transition and exact-k reduction | [Split](lean/Split.lean): `ledger_step`; [Absent](lean/Absent.lean): `solve` |
| Integer bounds for branching, subsets and transitions | [Accounting](lean/Accounting.lean): `depth_scale`, `guess_count`, `transitions` |

The formalization represents permutations by strict total orders, distance by minimum deletion to a common suborder, and the capacity test by existence of at least $k$ distinct rankings. The classical identities with $n-\mathrm{LCS}$, symbol moves and the $n!$ available rankings are used at the paper interface. `Plan` is a propositional specification of branching trees. Lean does **not** verify Python execution or a machine-time model. Counting work per node, interpreting the estimates asymptotically, and the conditional lower bound are paper arguments. The latter uses [Impagliazzo–Paturi–Zane, Corollary 2](https://doi.org/10.1006/jcss.2001.1774) and [Habib, §3, Proposition 3.6](https://arxiv.org/abs/2608.05544v2) as external inputs.

## Authorship and status

AI tools assisted substantially in mathematical exploration, drafting, formalization and checking. This is a preprint, not a claim of peer review or priority. The original material is [MIT licensed](LICENSE); cited works and third-party dependencies retain their own licenses.
