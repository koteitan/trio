[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-kids

case C2: the values of the counted children of `r` in `M[n]` (`C2Kids6`)

Status: 🚨 open

## Lemma

Case C2, `n ≥ 2`, `σ` a valuation of `N = M[n]` with `Good3`, `CL M r = Lc0 ++ [c0]`, and not the shape `C2Len1 M q c0`:

1. if `c0 − 1` upgrades to `c0`, then `o_N(d) = o_M(d)` for every `d ∈ Lc0` — **proved** (`c2Kids6_field1_upg`),
2. if `c0` has a counted child in `M` and `o_N(c0) = ψ_s(y)` with `y ≠ 0`, then `o_M(c0) = ψ_s(yM)` with `y ≤ yM` — open.

The open statement is field 2 alone: `C2Kids7`. `hK6_of_K7` derives the hypothesis `hK6` of `translation_order_res30` from `T2AtV3 (fun M ρ => C2Kids7 M ρ)`.

Lean: `C2Kids6`, `T2C2Kids6` (`V3C2Kids6.lean`), `C2Len1` (`V3C2Shape2.lean`), `depS_C2_gen`; `C2Kids7`, `T2C2Kids7`, `depS_C2_untopped`, `no_next_upg_child_e2`, `c2Kids6_field1_upg`, `c2Kids6_of7`, `hK6_of_K7` (`V3AQSC2KidsF1.lean`, namespace `Ytosk.AQS`)

## Tree

No children. This lemma is a leaf.

## Points

- Field 1 is proved in both cases. If `c0 − 1` does not upgrade to `c0`: `depS_C2_gen` (the closure of the changed calls stays in `subtree(q) ∪ {rank ≥ rk(o, r)} ∪ {columns ≥ c0}`). If it does (`V3AQSC2KidsF1.lean`, green, axioms `propext`, `Classical.choice`, `Quot.sound`): `c0` is an upgrade target and counted, so it is not topped; it has a last child `s1`, which is not its bump child. `c0` has row 2 equal to 1, so no child of `c0` is the target of an upgrade from the column before it (`no_next_upg_child_e2`: the target of `upg i = i + 1` has `P_1 = P_0 = m` with row 2 of `m` equal to 0). So the closure stays in `subtree(q) ∪ {rank ≥ rk(o, r)} ∪ {columns ≥ s1} ∪ {(o, c0)}` (`depS_C2_untopped`), and `(o, d)`, `d < c0` a counted child of `r`, is outside.
- `depS_C2_untopped` does not use `upg M (c0 − 1) = some c0`; it uses only "`c0` is not topped, and `s1` is not the target of an upgrade from `s1 − 1`". It also shows that `v(c0)` is outside the closure: `v_N(c0) = v_M(c0)` whenever `c0` is not topped and row 2 of `c0` is 1.
- The 86 sets contain no instance of field 1 in the upgrade case: of the 2,462 distinct C2 frames (`probes/c2_frames.json`, collected from `tmp/codex/seedfo_C2_shapes_20261104`), 2 have `upg(c0 − 1) = c0`, and both have the shape `C2Len1` (`probes/f1_upg.py`). The earlier "0 failures on the 86 sets" for field 1 in this case was therefore vacuous.
- Standard instances exist. `probes/gen_up.py` builds them from the recorded frames (`B = block(q) ++ random tail`, `M′ = P ++ B ++ B ++ block(q)`, standardness by yaBMS `bms -s`): 72 distinct frames in the upgrade case off `C2Len1` (seeds 11, 12; logs `probes/gen_up_11.log`, `gen_up_12.log`). In all 144 pairs (`n = 2, 3`): field 1 holds, every changed call in `(r, q)` is at a column `≥ s1` or is `(o, c0)`, `v_N(c0) = v_M(c0)`, `o_N(c0) ≠ o_M(c0)`, and field 2 holds. Smallest: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(4,2,1)(4,2,0)(5,3,0)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(4,2,1)(4,2,0)(5,3,0)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(4,2,1)`.
- Structure of every recorded C2 frame (first 400 of `c2_frames.json`, `probes/dbg.py`): `q = (e0(r) + 1, e1(r) + 1, 1)`, only `q − 1` upgrades to `q`, `x` is the bump child of `q` (`t2_qn_struct`), and `x − 1` upgrades to a proper ancestor of `r`.
- Field 2 concerns four frames with a path of length 2 (`c0 → w1 → q − 1`). It is the switch of the trigger at `c0`: the same core as `../t2-seed-frames/qr-no-switch`.
- Field 2 was measured with 0 failures on the 86 sets. Not proved.
