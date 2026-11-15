[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qr-no-switch

case qr: the trigger at the last child before `x` does not switch off in the drop (`QRNoSwitchD`)

Status: 🚨 open

## Lemma

Case qr: `P_0(x) = P_2(x) = r`, no column upgrades to `x`, `CL M r = L′ ++ [c] ++ [x]`, and `upg M (x − 1) ≠ none`. Let `T = M.take x`, `V = v(r)`, `B′ = spArg(V, 0, Σ_{d ∈ L′} o_M(d))`, `o_M(c) = ψ_s(y)`, `o_T(c) = ψ_s(y′)`.

If `B′ ≠ 0`, `y′ ≠ 0`, `y′ ≤ y`, `B′ < y` and `Ω_V < ψ_s(y)` (the trigger holds in `M`), then `B′ < y′`.

**The statement is not proved, and it is not needed.** Its only consumer, `qr_w1_of`, holds without it (`qr_w1_free`). The seed bundle of the level of `translation_order_res10` follows from `SeedVFResV3R21` without the field `pf.qr`: `seedVFResV3R5_of_Q`, `hVF5_of_Q`.

Lean: `QRNoSwitchD` (`V3QRNoSwitchD.lean`), `QRNoSwitchC` (`V3QRNoSwitchC.lean`), `qr_c_facts`, `qr_c_unchanged`; consumer: `qr_w1_of` (`V3QRW1.lean`); `qr_w1_free`, `qrRelR_holds`, `SeedVFResV3R21Q`, `seedVFResV3R5_of_R21`, `seedVFResV3R5_of_Q`, `hVF5_of_Q` (`V3AQSQRFree.lean`, namespace `Ytosk.AQS`); `order_noqr`, `inv3V3_noqr`, `surj_noqr` (`draft_assembly_noqr.lean` in this directory, not part of the build)

## Tree

No children. This lemma is a leaf.

## Points

- **The residual can be dropped.** `QRNoSwitchD` is used in one place: `qr_w1_of` (`V3QRW1.lean`), which proves `X ≤ B` for `B = step V B′ (o_M c)` (the state of `r` in `M` before `x`) and `X = step V B′ (o_T c)` (the state of `r` in `T`), and used the residual to exclude the case "`M` triggers at `c`, `T` does not". In that case `B = H(s, y)` with `B′ < y`, and `X = B′ + o_T(c) ≤ B′ + o_M(c) ≤ H(s, y)`: the first step is `o_T(c) ≤ o_M(c)` (the drop lemma, `PO`), the second is the existing term lemma `add_le_H` (`SP.lean`: `b < y → b + ψ_s(y) ≤ H s y`). So `X ≤ B` holds whether or not the trigger switches. Proved: `qr_w1_free` (`V3AQSQRFree.lean`, green, axioms `propext`, `Classical.choice`, `Quot.sound`).
- How the field disappears from the bundle. `SeedVFResV3R21Q` is `SeedVFResV3R21` without `pf.qr`. `seedVFResV3R5_of_Q` builds `SeedVFResV3R5` from it: the field `qr` of `SeedPFResV3R4` (`QRRelR`) is `qrRelR_holds`; every other field has hypotheses that exclude the case qr (`q ≠ r`, or an upgrade to `x`), so there `pf.qr` is vacuous and the existing chain `SeedVFResV3R21 → … → SeedVFResV3R5` applies (`seedVFResV3R5_of_R21`). It needs `HSibColV2`, `T2BelowAtV3U2`, `T2VRASeedC`, `T2VRAQNDom`, which are hypotheses of the top theorem.
- A plug-in of the form `… → T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ)` is not possible, because that type contains the statement `QRNoSwitchD` itself. The top theorems have to be re-assembled from the level of `SeedVFResV3R5`. `draft_assembly_noqr.lean` (green; checked with the command in its header; axioms `propext`, `Classical.choice`, `Quot.sound`) does it: `order_noqr` (order preservation, through `translation_order_res10`), `inv3V3_noqr` (every standard matrix has `Inv3V3`, through `inv3V3_all`, because `inv3V3_res` … `inv3V3_res29` are private) and `surj_noqr` (surjectivity with `HCntRoot2`, the chain `translation_surj_res30L` … `res39` repeated on top of the first two). They take `hVF21Q` in place of `hVF21` and do not take `hK6` (`C2Kids6` is proved: `hK6_holds`, see `../../c2-kids`); 15 of the 17 order residuals remain as hypotheses, one of them with a field less.
- Term check of the inequality (`probes/term_xb.py`, `term_xb_big.py`): for standard `s`, `y`, `y′ < y`, `B′ < y`: `B′ + ψ_s(y′) < H(s, y)`. 0 failures on all 41,183,739 triples with `B′`, `y`, `y′` of size ≤ 5 and `s` of size ≤ 3, and on 1,281,426 random triples of size ≤ 8 (14,985 of them with `B′` and `y` sharing a nonzero part above `Ω_{s+1}`).
- Instances (`probes/collect_qrd.py`, the 74 sets below 30 MB): 547 distinct matrices with `upg M (x − 1) ≠ none`, `B′ ≠ 0` and the trigger at `c` in `M`. In all of them `L′` has one element, `o_T(c) ≠ o_M(c)`, `T` triggers too (the statement `QRNoSwitchD` holds), and `X ≤ B` (`probes/check_xb.py`).
- The statement itself was also tested off the recorded shapes (`probes/gen_qrd.py`, logs `probes/gen_qrd_31.log`, `gen_qrd_32.log`): random surgery on the 547 instances (insert, delete, change or repeat columns after `r`, up to many rounds; standardness by yaBMS) gives 6,474 new open instances. In all of them `L′` has one element, `o_T(c) ≠ o_M(c)`, `s = s′`, and `B′ < y′` holds. No counterexample to `QRNoSwitchD` is known.
- Shape of the instances (`probes/dshape.py`, log `probes/dshape.log`; the 6,873 distinct recorded and generated instances): every child of `r` has the column of `x`; `r` has 3 children (6,855) or 4 (18); the sibling `d` before `c` always has the fixed shape described below (subtree `[d, d+1, d+2]`, `d + 1` its bump child, `d + 2` a leaf that upgrades to `c`). The surgery did not produce an instance with another shape of `d`.
- The statement itself is of the type "the change of the value of the last leaf does not switch a trigger". Its neighbour `../../c2-kids` (second field) was of the same type and is now proved, also without excluding the switch: both use the term fact `add_le_H`.
- Proved earlier: the case `B′ = 0`; `s = s′`, `0 < y′ ≤ y` and the second component of the trigger (`qr_c_facts`); if `upg M (x − 1) = none` the value of `c` does not change (`qr_c_unchanged`).
- Measured earlier on 197 instances (`tmp/claude/qr_gap.py`): `y′ ◁ y`; `B′ < head(y′)`; `head(y)` comes from the trigger rewriting `H` at the first counted child `e1` of `c`; `v(d) > v(e1)`. 182: `e1` is the only counted child of `c` and `x − 1` is in its subtree. 15: two counted children, the head does not change.
- The sibling `d` (the only element of `L′`) has a fixed shape (`tmp/claude/qr_d_shape.py`): its subtree is `[d, d+1, d+2]`, `d + 1` is the bump child, `d + 2` is a leaf with `upg(d + 2) = c`, `c = d + 3`, `v(d + 2) = v(c)`. So `B′ = o(d) = ψ_{v(d)}(0)` with `v(d) = v(r) + ω^(1 + ω^(ψ_{v(c)}(0)))`, and the statement is a threshold statement about `c` alone: `arg_M(c) > ψ_{v(d)}(0)` implies `arg_T(c) > ψ_{v(d)}(0)`.
- Leaf substitution (`tmp/claude/qr_subst.py`, `lsp.py`): in all 197, `y′` is `y` with some occurrences of `ℓ = o_M(x − 1)` replaced by `ℓ′ = o_T(x − 1)`, and no replaced occurrence is before or properly above the first position where `B′` and `y` differ. These two facts and a term lemma give the statement, but both facts are specific to this frame.
- Routes to the statement itself that failed: (1) `◁` and comparisons of components are too weak (one instance has no gap). (2) The induction "some column `f` on the path has `v(f) ≥ v(d)`, and above it every column is a first counted child" fails (59 without such `f`; 102 where `f` has no counted child in `T` and its `v` changes): the change also enters `v` through the bump terms (`tmp/claude/qr_path.py`). (3) The shape of the head is not preserved along the path (39 of 197 keep it at all levels; `tmp/claude/qr_topshape.py`). (4) A general invariant "leaf substitution is stable" fails for a general drop: 37–77% of the columns whose `o` changes are not leaf substitutions (a summand of the parent's `v` disappears when `x` is a bump child; the normalization changes the structure, e.g. `Ω_ω + 1 → Ω_1`).
- Candidate for the statement itself, not tried: "a nonzero argument of `v` at a column whose `v` changes stays nonzero in the drop", from the drop inputs (`VSmallNew`, `ua`).
- Other probes: `tmp/claude/measure_noswitch.py` … `measure_noswitch4.py`, `noswitch_ex.py`, `noswitch_path.py`, `noswitch_shape.py`.
