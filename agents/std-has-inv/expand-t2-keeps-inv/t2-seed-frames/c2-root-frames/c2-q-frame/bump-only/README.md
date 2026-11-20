[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# bump-only

every standard matrix: a bump child whose child reaches the row 1 of its parent is the only child of the parent (`BumpOnly`)

Status: 🚨 open

## Lemma

For a standard matrix `M` (at every step context, `T2AtV3`): if `b` is a child of `w` with `col(b) = bump(w)`, and `c` is a child of `b` with `e1(w) ≤ e1(c)`, then `children(w) = [b]`.

Lean: `BumpOnly` (`V3C2Take.lean`, namespace `Ytosk.AC2`); hypothesis `hBO` of the top theorems `translation_order_res65`, `translation_surj_res75` (`V3C2Take.lean`).

## Tree

No children. This lemma is a leaf.

## Points

- Why it is needed (2026-11-20): in case C2 with a topped `c₀`, the children of `r` from `c₀` to `q` form the sibling chain of bump blocks; the chain is assembled from the C1 lemmas of `decP` (`decPShape2_C2`), the columns (`col_eq_q_C2`), `P_1 = r` (`par1_r_C2`), the rows (`sib_rows_C2`) and the single children of the blocks (`sibChain_of_single`). The child of the bump child is single by `SibDec` and `BumpLeaf` (`block_kid_single`); that the bump child is the only child of the block is this lemma (`sibSingleW_of_bumpOnly`). See [c2-chain-path](../c2-chain-path/README.md).
- It strengthens the invariant `BumpLeaf` (`V3InvPsi.lean`), which has the same premise and concludes that `b` is the last child of `w` (and that `c` is a leaf with row 2 `0`, the last child of `b`).
- Measured (`../c2-chain-path/probe_bumponly.py`, `../c2-chain-path/probe_bumponly.log`): 245,493 cases on 20,000 matrices of `std_b`, 20,000 of the low region and the two sibling-duplication families (196,645 and 150,051 matrices), 0 exceptions.
- A route: `BumpLeaf` is a field of the structural invariant `SInvX`, proved for every standard matrix by induction over the expansions (`sInvXJ_std`); `BumpOnly` would be added there, or proved from the order of sibling subtrees (adjacent sibling subtrees are lexicographically non-increasing; 1,343,788 pairs, 0 exceptions, `../c2-chain-path/probe_sibsub.py`): an earlier child `b₀` of `w` would be a bump child whose subtree is below that of `b`. Not tried.
