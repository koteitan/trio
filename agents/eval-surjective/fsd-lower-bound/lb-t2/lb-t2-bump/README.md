[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-t2-bump

`HCntRoot2` when `x` is the bump child of `q = P_0(x)`

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

Class bump (`ClsBump A`): the last column `x` is the bump child of `q = P_0(x)` (`∃ q, par A 0 x = some q ∧ col A x = bump A q`). For `A` as in `HCntRoot2` and in this class, with `N = A[k+2]` and the last root `Rt`:

`fsD(o_A(Rt), k) ≤ o_N(Rt)`.

For a standard `A` the class is the case `q ≠ r` (`r = P_2(x)` the bad root), and then `P_0(q) = r`. The base call is `(o, r)`. The statement is proved from its two children: `q` is the last counted child of `r` (bump-qn), or it is not (bump-c).

Lean: `ALbB.ClsBump`, `ALbB.HCntRoot2Bump`, `ALbB.hCntRoot2Bump_of_sub`, `ALbB.hCntRoot2Bump_of` (`V3ALbBMain.lean`); `ALbB.hCntRoot2Bump_of_base`, `ALbB.hCntRoot2Bump_of_baseC` (`V3ALbBC.lean`); `ALbB.hCntRoot2Bump_res` (`V3ALbBWire.lean`); `ALbB.hCntRoot2Bump_of_leaves`, `ALbB.hCntRoot2Bump_leaves_res` (`V3ALbBAll.lean`); `ALbB.hCntRoot2Bump_of_leaves3` (`V3ALbBForm.lean`); `ALbB.hCntRoot2Bump_of_leavesA` (`V3ALbBFlowA.lean`)

## Tree

- 🟡 [bump-qn](bump-qn/README.md) — `HCntRoot2` on class bump when `q` is the last counted child of `r` (`HCntRoot2BumpQn`)
- 🟡 [bump-c](bump-c/README.md) — `HCntRoot2` on class bump when `q` is not the last counted child of `r` (`HCntRoot2BumpC`)

## Points

- Class predicate: bump if `col x = bump q`; otherwise upg if `upg(x − 1) = x`; otherwise cnt. These are the classes of `tmp/claude/t2base.py`, and they are exhaustive by definition. `ALbB.ClsBump` is the first disjunct of `ALbC.HCntRoot2Rest` (`V3ALbCMain.lean`), so `ALbC.hCntRoot2_of_classes` applies. Measured (`p1_forms.py`, `std_a` capped at 6,000): bump 66, upg 74, cnt 787; no matrix is both bump and upg.
- In Lean the class bump is the case `q ≠ r` of the `t = 2` seed analysis. `t2_qn_struct` (`V3InvT2.lean`): for a standard `A` with `q = P_0(x) ≠ r`: `col x = bump q`, `q` is not a bump child of `P_0(q)`, row 2 of `P_0(q)` is 0, `CL A q = []`. `par0_q_t2` (`V3T2SeedQNV.lean`): `P_0(q) = r`. Conversely `col x = bump q` gives `q ≠ r`, since row 1 of `x` is larger than row 1 of `r` (used in `hCntRoot2BumpQn_of`).
- **False form: the relation at the planned bases `(v, q)` and `(o, q)`.** For `k ≥ 2` (`n ≥ 4`) the lower bound fails there (`p2_chain.py`, `std_a` capped at 6,000: 66 of 66 at `n = 4` and `n = 5`; `p3_low.py`, 4 sets capped at 6,000: 1,010 of 1,044 at `n ≤ 5`; the other 34 fail at larger `n`, one of them checked at `n = 6`). Reason: `v_A(q) = V + ω^(S+1)` and `v_N(q) = V + ω^S` for every `n`, while `fsD(v_A(q), k) = V + ω^S·k` (up to absorption in `V`). The earlier measurement used only `n = 2, 3`. Smallest shape: `(0,0,0)(1,1,1)(2,1,1)`, with `o_N(q) = ψ_ω(Ω_{ω·n})` and `fsD(o_A(q), k) = Ω_{ω·k}`.
- The base is `(o, r)` (`p3_low.py`; `std_a`, `Cprime`, `ext1`, `expP` capped at 6,000; `n = 2 … 5`; 1,044 instances): it is the lowest call from which both bounds hold upward; every changed call above it has exactly one changed dependency; the changed calls outside the low set are exactly the upward closure of `(o, r)`; the upper bound holds at every changed call (43,308 call instances). No instance has `q` as a bump child of `P_0(q)`.
- Sub-classes, counted on the 80 sets below 100 MB capped at 6,000 each (`bump-c/p5_cbase.py`): qn 31,510, C 6,001. In qn the low set is `{(v, q), (o, q)}`. In C it also contains the column `q − 1` (which upgrades to `q`) and the calls above it inside the subtree of `r` (3 to 15 further calls in the 55 instances of the 4 sets).
- The chain above the base is the same in both sub-classes and is proved (`t2_engine_bump`, `V3ALbBMain.lean`): the calls before `r` that depend on `o(r)` (`DepX A r`) carry the sandwich, the other calls before `r` keep their values. It uses the engine `ALbE.lb_engine_chain'` (`V3ALbESet.lean`) with `D = E = DepX A r` below `r + 1`, base `Bo = {r}`.
  - `lb_engine_gen` does not fit: nothing depends on `o(x)` (`x` is a bump child without children), so `DepX A x = {(o, x)}`.
  - Frames before `r` in `N` are those of `A`: `children_N2g`, `topped_N2g`, `isUpg_topped_take`, `upgN_eq`, `par_gexp_pre`. Values outside the set: `agree_gexp` (`V3ExpT2B.lean`, stated with `DepS A (SR r)`; `depX_of_depS_SR`), and `vr_N` for `v(r)`.
  - Shapes (`oShapeD_r`, `vShape_r`, `V3ALbBShape.lean`): `hOS_t1X` and `dv_shapeX` need the last column, so they are applied to the prefix `A.take (r + 1)` and transported. `isUpg` can differ between `A` and the prefix (a column `≥ r` may upgrade to an ancestor before `r`), in one direction only; a counted child of `A` is counted in the prefix (`counted_take`), `DepX A r ⊆ DepX (A.take (r+1)) r` at the columns `≤ r` (`dep_take`), and the shape in `A` follows by inverting the derivation of `DepX A r`.
  - At a call before `r` that does not depend on `o(r)` the value is unchanged, and `fsD(t, k) ≤ t` holds for every term (`fsD_natT_le`). So the conclusion at `Rt` does not need `DepX A r true Rt`.
  - `hLeaf` is trivial: the old value at the base has a non-zero argument.
- Upper bound at the base: the second group of `T2BelowResXU2` (`V3T2BelowNarrow.lean`, the body of `T2BelowAtV3U2`, open lemma `t2-below`): for the seed column `p` (`T2Seed`; for `q ≠ r` the seed is `P_0(q) = r`), `Lhd z (σ.o p) (ρ.o p)`.
- `hCntRoot2Bump_of_base` (`V3ALbBC.lean`): for any predicate `Sub` on matrices, the relation at the base on class bump with `Sub` (`BumpBase Sub`: strict lower bound, and `o_A(r) = ψ_{v(r)}(X)` with `X ≠ 0` not a successor) gives `HCntRoot2` on class bump with `Sub`. Hypotheses: `HDropV3`, `HFrameV3`, `T2BelowAtV3U2`, `Inv3V3` of every standard matrix.
- `hCntRoot2Bump_of_leavesA` (`V3ALbBFlowA.lean`): `HCntRoot2Bump` from the three open statements of the tree below (`C1RuleCA`, `C1RuleBA`, `BumpBase SubC2`) and the order residuals `HDropV3`, `HFrameV3`, `T2BelowAtV3U2`, `HSibColV2`, `SeedVFResV3R21`, `T2VRAQNDom`, `T2VRASeedC`, `Inv3V3` of every standard matrix. `hCntRoot2Bump_leaves_res` (`V3ALbBAll.lean`): from the 17 order residuals of the top theorem, with `C1Form` still as a hypothesis (it is proved in `V3ALbBForm.lean`).
- All files are green with axioms `propext`, `Classical.choice`, `Quot.sound`: `V3ALbBTerm.lean`, `V3ALbBBase.lean`, `V3ALbBShape.lean`, `V3ALbBMain.lean`, `V3ALbBWire.lean`, `V3ALbBC.lean`, `V3ALbBC1.lean`, `V3ALbBFlow.lean`, `V3ALbBAll.lean`, `V3ALbBForm.lean`, `V3ALbBRuleC.lean`, `V3ALbBFlowA.lean` (checked with `leanman check`, and built).
- Probes in this directory: `p1_forms.py` (classes, values at `q`), `p2_chain.py` (bounds along the closure of `(v, q)`), `p3_low.py` (low set and true bases), `p4_b1.py` (frame of `r` in qn), `show.py` (values of one matrix and its expansions), `test_tq.py` (term lemma of qn). Logs: `p3_low_4sets.log`, `p4_b1_4sets.log`, `test_tq_554.log`.
