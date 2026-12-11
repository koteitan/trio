[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-arg-chain

case C1: the chain of frames below `r` exists, with the level field narrowed to `P_1(b)` (`C1ArgChZ4`; before: `C1ArgChZ2`)

Status: 🚨 open

## Lemma

Case C1 (`x` the last column, `r = P_2(x)`, `q = P_0(x) ≠ r`, `q` not the last counted child of `r`, `upg M (x − 1) = none`), `T = M.take x` with any valuation `τ`, `M` with `ρ`. The notation is that of [c1-lev-t](../README.md): `arg_T(c)`, `arg_M(c)` are the arguments of `o_T(c)`, `o_M(c)`; for a frame with `CL_M(c) = pre ++ [b]`, `B_M = spArg(v_M(c), 0, Σ o_M(pre))`; the step of `b` rewrites in `M` when `B_M < arg_M(b)` and `Ω_{v(c)} < o_M(b)`; a term is high when every summand is `≥ Ω_{v_M(b)+1}`. `C1ArgChZ4`: `ArgChZ4` holds at `r`, where `ArgChZ4` at `c` means one of:
- `CL_M(c) = []`;
- `CL_M(c) = pre ++ [b]`, the step of `b` does not rewrite in `M`, and `c = P_1(b)`, or row 2 of `b` is `0` and `P_1(b) = r` (`nn`);
- `CL_M(c) = pre ++ [b]`, the step of `b` rewrites in `M`, `B_M < arg_T(b)` if `pre` is nonempty and `arg_T(b)`, `arg_M(b)` are both high, and `ArgChZ4` holds at `b` (`tt`).

This is `C1ArgChZ` of [c1-lev-t](../README.md) without its field `v_T(b) ⊴ v_M(b)`, which the drop gives (`c1_drop_strong`), and with the level field of `nn` (`c = P_1(b)`, or row 2 of `b` is `0` and `v_M(k) ≤ v_M(c)` if `b` upgrades to `k`; the form `C1ArgChZ2`) replaced by a statement about the shape of `M` alone. The values come back by proved facts (`argZ2_of_Z4`, `c1ArgChZ2_of_Z4`), with `c₀` the last counted child of `r`:
- along the chain `v` does not decrease (a frame that rewrites has `Ω_{v(c)} < o(b)`, so `v(c) ≤ v(b)`: `v_le_of_trig`), so `v(c₀) ≤ v(c)` at every frame below `c₀`;
- a column `b` at or below `c₀` with `P_1(b) = r` upgrades only to `c₀` or to a later child `k ≤ q` of `r` (`c1_upg_target`: by `upg_spec` the target has row 0 `e0 r + 1`, so it is a child of `r`; an ancestor of `b` with that row 0 is `c₀`, and `b + 1` cannot pass `q`, the last child of `r`);
- every child of `r` up to `q` has the column of `q` (`c1_child_col`: `q` is not counted and not a bump child of `r`, so some column upgrades to `q`; then `P_1(q) = r` and `col q = (e0 r + 1, e1 r + 1, 1)`, the largest column of a child of `r`, and siblings do not increase, `t_child_col`); so `v(k) ≤ v(c₀)` by the sibling fact `HSibColV3`, a hypothesis of the top theorems (`sibColU_of_3`, `sibColW_of_U`, `sibColW_far`).

Top theorems `translation_order_res84`, `translation_surj_res94`. Two fields are left: `c = P_1(b)` or (row 2 of `b` is `0` and `P_1(b) = r`) at the `nn` frame, and `B_M < arg_T(b)` at the `tt` frames with `pre` nonempty and both arguments high.

Lean: `C1ArgChZ4`, `ArgChZ4`, `argZ2_of_Z4`, `v_le_of_trig`, `c1_upg_target`, `c1_child_col`, `c1_qm1`, `c1ArgChZ2_of_Z4`, `translation_order_res84`, `translation_surj_res94` (`V3C1ArgZ4.lean`); `C1ArgChZ2`, `ArgChZ2` (`V3C1Strong.lean`); `HSibColV3`, `sibColU_of_3` (`V3SibColLeaf.lean`), `sibColW_of_U` (`V3SibCol.lean`), `sibColW_far` (`V3AC2QCutB.lean`); `t_child_col` (`V3Tame.lean`); the use of the level field: `lev_of_field` (`V3C1ArgZ.lean`).

## Tree

No children. This lemma is a leaf.

## Points

- Measured (2026-12-11; `../probe_x1z.py`, `../x1z_sets.log`): the chain with these fields exists in every C1 matrix of the eleven sets (19,014 of the eight sets, 117,222 of `ext1x_t2`, `expP_t2_C`, `std_b`). Every chain ends `nn`; its depth is at most 4.
- The level field (2026-12-11; `../probe_x1upg.py`, `../x1upg_sets.log`; `../probe_lastv.py`, `../lastv_sets.log`): at the last frame, `P_1(b) = c` exactly when `b` does not upgrade. Otherwise `b` upgrades to a child `k` of `r` with `P_1(k) = r` (`k = q` at 507 of 529 frames of the three untopped sets; `c₀` is the last counted child of `r`), and `v(b) ≤ v(k) ≤ v(c₀) ≤ v(c)`. The field needs the chain: at the last counted child of an arbitrary column the inequality fails at 3,257 frames of the three untopped sets (the smallest has 12 columns; see the points of [c1-lev-t](../README.md)).
- The field `B_M < arg_T(b)` is asked at few frames: 1 in `descA_unt`, 1 in `descA_l15`, 34 in `std_b`. At the other `tt` frames with both arguments high, `pre` is empty, and there the field is proved (`B = 0`, `CL_T(b) = CL_M(b) ≠ []`). The 19-column example of `descA_unt` is in the points of [c1-lev-t](../README.md) (`r = 0`, `CL_M(r) = [1, 7]`, the frame `(0, 7)` rewrites with both arguments high). No general reason for the field is known.
- The narrowed level field (2026-12-11; `../probe_x1upg2.py`, `../x1upg2_sets.log`; `../probe_qc0.py`, `../qc0_sets.log`): at the last frame of every C1 matrix of the eleven sets, `P_1(b) = c`, or row 2 of `b` is `0` and `P_1(b) = r`. When `P_1(b) ≠ c`, the frame is never the first one (`c ≠ r`), and `b` upgrades to `k = b + 1 = q` (1,803 frames) or to `k = c₀`, an ancestor of `b` (49 frames). `col q = col c₀` and `P_1(c₀) = r` in all 136,236 C1 matrices with `c₀`; `q` is not always the next child of `r` after `c₀` (22,623 matrices), which is why `sibColW_far` is used rather than the adjacent form.
- Two general forms of the field are not available (2026-12-11; `../probe_f1f2.py`, `../f1f2_sets.log`). F1: "a counted child `b` of `c` with row 2 nonzero has `P_1(b) = c`" holds on 5,372,424 instances below SRO but fails above it (`(0,0,0)(1,1,1)(2,2,1)(3,1,1)` is standard and not below SRO), and no field of `Inv3W` gives it. F2: "every column below `c₀` that upgrades to `k` has `v(k) ≤ v(c₀)`" is false (205 cases; 18 columns: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(2,1,0)(3,2,1)(4,2,0)(5,2,0)(6,1,0)(7,1,0)(5,1,0)(6,2,0)(5,1,0)(6,1,0)(1,1,1)(2,1,1)`, `r = 0`, `q = 16`, `c₀ = 4`, `b = 8`, `k = 7`): so the values need `P_1(b) = r`, which `ArgChZ4` asks.
- Where the chain stops (2026-12-11; `../probe_x1p1.py`, `../x1p1_sets.log`): the field of `ArgChZ4` is a statement about the frame where the chain stops, not about the whole path of last counted children from `r`. On that path, `P_1(b)` lies strictly between `r` and `c` at 9 frames inside the chain (they rewrite: `v(b) = v(P_1 b) + 1 = v(c)`) and at 210 frames after the stop, never at the stop. Smallest: 18 columns `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,0,0)(2,1,1)(3,1,1)(4,0,0)(3,1,1)(3,1,0)(4,2,0)(5,2,0)(6,1,0)(2,1,1)(3,1,1)`, `r = 7`, `q = 16`, chain `7 → 8 → 12 → 13 → 14`, the frame `(13, 14)` has `P_1(14) = 12` and rewrites, and the chain stops at `(14, 15)` with `P_1(15) = r`. At the 136,236 stops: `P_1(b) = c` at 134,384, `b = q − 1` at 1,803 (`q − 1` always upgrades to `q` with `P_1(q − 1) = r` and row 2 zero, proved: `c1_qm1`), and `P_1(b) = r` with `b ≠ q − 1` at 49 (`b` upgrades to `c₀`). So "`P_1(b) = c` or `b = q − 1`" is false, and `ArgChZ4` keeps `P_1(b) = r`.
