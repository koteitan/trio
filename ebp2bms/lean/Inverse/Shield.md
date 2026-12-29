[← Back](../README.md) | [Chinese (Simplified)](Shield-zh-Hans.md) | [Chinese (Traditional)](Shield-zh-Hant.md) | [English](Shield.md) | [Japanese](Shield-ja.md) | [Korean](Shield-ko.md)

# Upper bounds on the interval containing the original exbToTrio

[Partition at subscript omega+1](OmegaPartition.md) | [Conversion by subscript](Index.md) | [Connection to the global proof](Width.md) | [Interval theorem](IndexLocalize.lean)

Write w for omega, W_x = psi_x(0) and A(x) = psi_0(W_x). For 0 < x < epsilon_0 the original conversion from googology-lean sends A(x) to a standard matrix. Here we study the outputs and **all matrices** reachable by arbitrarily many expansions from them.

## Recognizing the interval from the matrix

Use the parent relation determined by first entries. If a parent and child both have third entry 1, mark that child. Also mark all descendants of marked columns.

- Each child of a marked column must have second entry 0. Call this condition Pure.
- Additionally require that at most n parent-child edges can be followed downwards from a marked column. Call this condition Layer n.

For standard matrices the three conditions in each row are equivalent. Compare matrices lexicographically. Count M itself as the result of zero expansions.

| Condition | Range of M | Ytosk values after arbitrary expansions from M |
|---|---|---|
| Pure | M < 000 111 211 300 410 | All below A(epsilon_0) |
| Layer n | M < 000 111 211 300 400 ... (3+n,0,0) | All below A(u(n+3)) |

Set u(0) = 0 and u(k+1) = w^u(k). For n = 0 the upper matrix endpoint is 000 111 211 300. The endpoint itself evaluates to the upper bound on the right.

- [pure_iff and all_original](IndexShield.lean) characterize Pure and show that expansions from every output of the original map preserve it.
- [subscript and interval_iff](IndexSubscripts.lean) show that each column subscript v is standard and below epsilon_0 and establish the value bound. All descendants of marked columns have second entry 0, so the terms entering v through the overlap use only 0, sums and powers of w.
- [layer_iff and original_line](IndexLevels.lean) characterize Layer n. Its upper endpoint is precisely the matrix the original exbToTrio returns on A(u(n+3)).
- [below_index and separates](IndexLevelsRank.lean) show that under Layer n every column has v below u(n+3) and the value lies in the stated range.

These upper bounds are unconditional. At this stage we have yet to prove that every standard term in the right column occurs exactly once.

## Application to rank preservation

In the [remaining statement from Width](Width.md), restrict the input term a to below A(epsilon_0) and M to Pure matrices. Proving this restricted statement suffices by [ranks](IndexLocalize.lean) to establish TrioRankAt for every original positive subscript.

The key is [candidate_iff](IndexInitial.lean). Assuming the result for matrices below M, a term a of the same rank as M is below A(epsilon_0) exactly when M is Pure. In particular a Pure M belongs to the second row above for some finite n. Replace ranks by values for all expansions of M to obtain an upper bound A(u(n+3)) on its rank.

Theorem [closure](IndexLocalize.lean) gives an equivalence with Earlier top, combining evaluation, descent and cofinality on the whole interval. This suffices for rank preservation at the original outputs alone. Since the original output for x = 0 is empty, the [extended map](Index.md) retains the correction.
