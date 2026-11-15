[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-kids

case C2: the values of the counted children of `r` in `M[n]` (`C2Kids6`)

Status: ✅ proved

## Lemma

Case C2, `n ≥ 2`, `σ` a valuation of `N = M[n]` with `Good3`, `CL M r = Lc0 ++ [c0]`, and not the shape `C2Len1 M q c0`:

1. if `c0 − 1` upgrades to `c0`, then `o_N(d) = o_M(d)` for every `d ∈ Lc0`,
2. if `c0` has a counted child in `M` and `o_N(c0) = ψ_s(y)` with `y ≠ 0`, then `o_M(c0) = ψ_s(yM)` with `y ≤ yM`.

Proved at every `t = 2` step: `hK6_holds : T2AtV3 (fun M ρ => C2Kids6 M ρ)`, the exact type of the hypothesis `hK6` of `translation_order_res30`. No open lemma of the tree is used. Field 2 is proved without the hypotheses "not `C2Len1`" and "`c0` has a counted child" (`t2C2Kids7_holds`).

Lean: `C2Kids6`, `T2C2Kids6` (`V3C2Kids6.lean`), `C2Len1` (`V3C2Shape2.lean`), `depS_C2_gen`; field 1: `depS_C2_untopped`, `no_next_upg_child_e2`, `c2Kids6_field1_upg`, `C2Kids7`, `c2Kids6_of7` (`V3AQSC2KidsF1.lean`); field 2: `step_mono`, `ORel`, `frame_last_mono`, `oRel_of_no_cl`, `v_upg_eq_of_eqs`, `v_bump_mono_of_eqs`, `vRhs_N_eq`, `ChainK`, `ChainInv`, `c2_chain`, `t2C2Kids7_holds`, `c2Kids6_holds`, `hK6_holds` (`V3AQSC2Chain.lean`); corollaries at `c0`: `c2_last_oRel`, `c2_last_v` (`V3AQSC2Cor.lean`). Namespace `Ytosk.AQS`. The three files are green with axioms `propext`, `Classical.choice`, `Quot.sound`.

## Tree

No children. This lemma is a leaf.

## Points

- Field 2 is a monotonicity statement, and it holds because the changed calls form one chain. Between `M` and `N` the values before `q` change only through `v(q − 1)`, which reads `v(q)` by the upgrade `q − 1 → q`; `v_N(q − 1) ≤ v_M(q − 1)` is the existing `C2_vw_le`. `c2_chain` (induction on the rank over the closure `DepS M (SC2 M q r)`, calls before `q` of rank below `rk(o, r)`) proves the invariant `ChainInv`:
  - a changed `v` is at a topped column and does not grow. Two kinds: a leaf `t − 1` that upgrades to the next column `t` (`v(t − 1) = v(t)`, `v_upg_eq_of_eqs`), and a column whose last child `j` is its bump child and whose changed kid is the last child of `j` (`v_bump_mono_of_eqs`). A topped column has no counted child (`cl_nil_of_topped`), so its `o` is `ψ_v(0)` on both sides;
  - a changed `o` with unchanged `v` has exactly one changed counted child, and that child is the last counted child. Then `frame_last_mono` applies: one step of `sp` is monotone in its last summand (`step_mono`). The case "the trigger holds in `M` and not in `N`" needs no exclusion: `B′ + ψ_s(y′) ≤ B′ + ψ_s(y) ≤ H(s, y)` by `add_le_H` (`SP.lean`);
  - the relation carried at an `o`-call is `ORel`: `o_N ≤ o_M`, and a nonzero argument of `o_N` has the subscript of `o_M` and is at most its argument.
- The position invariant `ChainK`: the subtree of the column of a changed call ends at `t − 1`, where `t − 1` upgrades to `t`, and `t = q` or `v(t)` is a changed call of smaller rank. It gives the two structural facts above: the column after the subtree of a changed child is the next sibling `t`, a topped upgrade target, so it is not counted, and so are all later siblings (the local induction `climb`); a child of a column with row 2 equal to 1 is never such a target (`no_next_upg_child_e2`), so the changed kid of a bump child is its last kid and the bump child is the last child (`last_child_path`).
- The chain can pass through bump children and can leave the path to `q − 1`: if a column `t` on the path is topped, is an upgrade target, and its `v` changes, then `v(t − 1)` changes and the chain continues in the subtree of the previous sibling. In the 86 sets the chain passes through a bump child only at `c0` itself (the 2,288 frames with topped `c0`, where field 2 says nothing). The recorded frames and the frames made by `probes/gen_up.py`, `gen_f2.py` contain no frame where the chain leaves the path (`#detour targets: 0` in `probes/chain_inv.log`) and none with a bump child on the path below a `c0` that has a counted child (`probes/spine.py`). Standard examples (made by hand, standardness by yaBMS; `P = (0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)`, `Q = (3,2,1)(4,2,1)(5,1,0)(4,2,1)`, the matrix is `P B Q`): a bump child on the path, `B = (3,2,1)(4,2,1)(5,1,0)(4,2,1)(4,2,0)(5,3,1)(6,3,1)(7,2,0)`; a change that continues in the previous sibling, `B = (3,2,1)(4,2,1)(5,1,0)(4,2,1)(4,2,0)(5,3,1)(6,3,0)(5,3,1)(6,3,1)(7,2,0)`. `probes/show_chg.py` prints the changed calls.
- Measured before the proof (`probes/chain_inv.py`, log `probes/chain_inv.log`): on the 2,462 recorded C2 frames and 2,462 generated ones (4,923 with a last counted child; 9,846 pairs with `n = 2, 3`), and on six hand-made frames with the two blocks `B` above, `ChainK`, "a changed `v` is at a topped column and does not grow", "exactly one changed counted child, the last one", and `ORel` hold at every changed call (24,782 calls on the recorded and generated frames, 76 on the hand-made ones).
- Corollaries at the last counted child `c0` of `r`, without any open lemma (`V3AQSC2Cor.lean`): `c2_last_oRel` (`ORel` at `c0`) and `c2_last_v` (`v_N(c0) = v_M(c0)`, or `v_N(c0) ≤ v_M(c0)` and `c0` is topped without counted children). They are the `≤` forms of `C2LastShape` and `C2LastV` of `../c2-root-rel`, which are stated with `◁` and proved there from `T2BelowAtV3U2`.
- `σ` satisfies the `v`-equations of `M` at the columns `i < x − 1`, `i ≠ q` (`vRhs_N_eq`); the engine uses only this, `C_cl_eq` (`CL N i = CL M i`) and `C_dep_agree` from the structure of `N`.
- Field 1. If `c0 − 1` does not upgrade to `c0`: `depS_C2_gen` (the closure stays in `subtree(q) ∪ {rank ≥ rk(o, r)} ∪ {columns ≥ c0}`). If it does: `c0` is an upgrade target and counted, so it is not topped; it has a last child `s1`, which is not its bump child; no child of `c0` is the target of an upgrade from the column before it. So the closure stays in `subtree(q) ∪ {rank ≥ rk(o, r)} ∪ {columns ≥ s1} ∪ {(o, c0)}` (`depS_C2_untopped`).
- The 86 sets contain no instance of field 1 in the upgrade case off `C2Len1`: of the 2,462 distinct C2 frames (`probes/c2_frames.json`, collected from `tmp/codex/seedfo_C2_shapes_20261104`), 2 have `upg(c0 − 1) = c0`, and both have the shape `C2Len1` (`probes/f1_upg.py`). The earlier "0 failures on the 86 sets" for field 1 in this case was vacuous. `probes/gen_up.py` builds 72 standard instances (`B = block(q) ++ random tail`, `M′ = P ++ B ++ B ++ block(q)`); field 1 holds in all.
- Field 2 on the 86 sets: `c0` has a counted child (so that field 2 says something) only at the 170 frames of the shape `C2Len1` and at 4 other frames (path `c0 → w1 → q − 1`); at the other 2,288 frames `c0` is topped (`probes/spine.py`). `probes/gen_f2.py` builds 112 more frames with paths of length 2 to 4; field 2 holds in all 224 pairs.
- Structure of the recorded C2 frames (the first 400 of `c2_frames.json`, `probes/dbg.py`): `q = (e0(r) + 1, e1(r) + 1, 1)`, only `q − 1` upgrades to `q`, `x` is the bump child of `q` (`t2_qn_struct`), and `x − 1` upgrades to a proper ancestor of `r`.
- The method (a chain of changed calls with `ORel`, `step_mono`, `ChainK`) does not use the special form of the seed. It is a candidate for other statements of the type "the value of the last leaf goes down, the values above do not go up" whose closure is one chain.
