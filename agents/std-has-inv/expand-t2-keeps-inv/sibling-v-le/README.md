[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# sibling-v-le

for adjacent same-column siblings `u < w`, `v(w) ≤ v(u)` (`HSibColV3`)

Status: ⬜ open

## Lemma

For every standard `N ≠ SRO` with valuation `τ` (`Cons`, `Rk`, `Good3`): let `u < w` be children of `p` with no child of `p` between them, `col u = col w ≠ bump N p`, not both counted children of `p`, and suppose `w` has a bump child that has a child. Then `v(w) ≤ v(u)`.

Lean: `HSibColV3`, `SibColU3`, `sibColU_of_3` (`V3SibColLeaf.lean`), `decPSibM_of_sibCol` (`V3SibMerge.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- This is one of the unsolved cores of the order side. Type: "monotonicity at the last leaf" (a generalization of the drop lemma `drop_all_H`).
- The statement is over all standard matrices, although it is used at the `t = 2` seed (`decP` with `c0` not topped, the earlier `HCanonHard`).
- Proved: the cases where `w` has no bump child, or every bump child of `w` is a leaf (from the lexicographic comparison of sibling subtrees `S1_std`, and a comparison with `natT`).
- Measured: the general statement "same-column siblings do not increase in `v` and `o`" has 0 exceptions on the 86 sets (19.69 million matrices; `tmp/claude/measure_sibv.py`).
- The open case has about 240,000 instances in 6 sets (`tmp/claude/sibcolu3_shape.py`). In 99.6% `u` is topped and counted, and `w` is topped and upgraded from `w − 1`. In 45% the two subtrees are equal as lists of columns and differ only in the upgrade of the last column.
- Routes that failed: (1) transferring `S1` to values by induction on the length is circular. (2) "Subtrees of the same shape have the same value" is false: the upgrade of the last column depends on the next column. (3) Carrying the statement through the expansions (`tmp/claude/sibcol_exp.py`): pairs inside the copies are copies of pairs of `M[n − 1]`, but for pairs before the copies about 28% change their values, which is again the propagation of a value change.
