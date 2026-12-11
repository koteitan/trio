[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# bump-only

every standard matrix: a bump child whose child reaches the row 1 of its parent is the only child of the parent (`BumpOnly`)

Status: ✅ proved (2026-12-11)

## Lemma

For a standard matrix `M` (at every step context, `T2AtV3`): if `b` is a child of `w` with `col(b) = bump(w)`, and `c` is a child of `b` with `e1(w) ≤ e1(c)`, then `children(w) = [b]`.

Lean: `BumpOnly` (`V3C2Take.lean`, namespace `Ytosk.AC2`); proved as `bumpOnly_std` for every standard matrix other than `SRO`, and `hBO_holds` discharges the hypothesis `hBO` of `translation_order_res65`, `translation_surj_res75`, giving `translation_order_res66`, `translation_surj_res76` (`V3C2BumpOnlyStd.lean`; axioms `propext`, `Classical.choice`, `Quot.sound`).

## Tree

No children. This lemma is a leaf.

## Points

- Why it is needed (2026-11-20): in case C2 with a topped `c₀`, the children of `r` from `c₀` to `q` form the sibling chain of bump blocks; the chain is assembled from the C1 lemmas of `decP` (`decPShape2_C2`), the columns (`col_eq_q_C2`), `P_1 = r` (`par1_r_C2`), the rows (`sib_rows_C2`) and the single children of the blocks (`sibChain_of_single`). The child of the bump child is single by `SibDec` and `BumpLeaf` (`block_kid_single`); that the bump child is the only child of the block is this lemma (`sibSingleW_of_bumpOnly`). See [c2-chain-path](../c2-chain-path/README.md).
- It strengthens the invariant `BumpLeaf` (`V3InvPsi.lean`), which has the same premise and concludes that `b` is the last child of `w` (and that `c` is a leaf with row 2 `0`, the last child of `b`).
- Measured (`../c2-chain-path/probe_bumponly.py`, `../c2-chain-path/probe_bumponly.log`): 245,493 cases on 20,000 matrices of `std_b`, 20,000 of the low region and the two sibling-duplication families (196,645 and 150,051 matrices), 0 exceptions.
- **Proof (2026-12-11, `bumpOnly_std`).** The order of sibling subtrees is already proved for every standard matrix: `S1_std` (`V3S1Std.lean`; `S1`, `V3PDef.lean`: the subtrees of adjacent siblings, as lists of columns, do not increase lexicographically). (The handoff of 2026-11-20 said that no invariant had this order; that was wrong.) With it:
  - `BumpLeaf` makes `b` the last child of `w`. Suppose a child `a` of `w` right before `b`.
  - Every child of `w` is a bump child (`all_bump_of_last`, from `SibDec`, `Z1C`, `BumpE2`), so `col(a) = col(b)`.
  - The first child `b + 1` of `b` has `e1(b + 1) ≥ e1(c) ≥ e1(w)` (`SibDec` on the children of `b`).
  - `S1` on `a`, `b`: the first columns agree, so the subtree of `a` has a second column (else it is a proper prefix, smaller), which is a child `a + 1` of `a` with `col(b + 1) ≤ col(a + 1)`, so `e1(a + 1) ≥ e1(w)`.
  - `BumpLeaf` for `w`, `a`, `a + 1` makes `a` the last child of `w`, a contradiction.
