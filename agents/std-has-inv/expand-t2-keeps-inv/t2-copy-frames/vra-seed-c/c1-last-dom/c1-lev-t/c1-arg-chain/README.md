[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-arg-chain

case C1: the chain of frames below `r` exists without the field about `v(b)` (`C1ArgChZ2`)

Status: 🚨 open

## Lemma

Case C1 (`x` the last column, `r = P_2(x)`, `q = P_0(x) ≠ r`, `q` not the last counted child of `r`, `upg M (x − 1) = none`), `T = M.take x` with any valuation `τ`, `M` with `ρ`. The notation is that of [c1-lev-t](../README.md): `arg_T(c)`, `arg_M(c)` are the arguments of `o_T(c)`, `o_M(c)`; for a frame with `CL_M(c) = pre ++ [b]`, `B_M = spArg(v_M(c), 0, Σ o_M(pre))`; the step of `b` rewrites in `M` when `B_M < arg_M(b)` and `Ω_{v(c)} < o_M(b)`; a term is high when every summand is `≥ Ω_{v_M(b)+1}`. `C1ArgChZ2`: `ArgChZ2` holds at `r`, where `ArgChZ2` at `c` means one of:
- `CL_M(c) = []`;
- `CL_M(c) = pre ++ [b]`, the step of `b` does not rewrite in `M`, and `c = P_1(b)` or row 2 of `b` is `0` and `v_M(k) ≤ v_M(c)` if `b` upgrades to `k` (`nn`);
- `CL_M(c) = pre ++ [b]`, the step of `b` rewrites in `M`, `B_M < arg_T(b)` if `pre` is nonempty and `arg_T(b)`, `arg_M(b)` are both high, and `ArgChZ2` holds at `b` (`tt`).

This is `C1ArgChZ` of [c1-lev-t](../README.md) without its field `v_T(b) ⊴ v_M(b)`, which the drop gives (`c1_drop_strong`). Two fields are left: the level field of `nn`, about `M` alone, and `B_M < arg_T(b)` at the `tt` frames with `pre` nonempty and both arguments high.

Lean: `C1ArgChZ2`, `ArgChZ2` (`V3C1Strong.lean`); the use of the level field: `lev_of_field` (`V3C1ArgZ.lean`).

## Tree

No children. This lemma is a leaf.

## Points

- Measured (2026-12-11; `../probe_x1z.py`, `../x1z_sets.log`): the chain with these fields exists in every C1 matrix of the eleven sets (19,014 of the eight sets, 117,222 of `ext1x_t2`, `expP_t2_C`, `std_b`). Every chain ends `nn`; its depth is at most 4.
- The level field (2026-12-11; `../probe_x1upg.py`, `../x1upg_sets.log`; `../probe_lastv.py`, `../lastv_sets.log`): at the last frame, `P_1(b) = c` exactly when `b` does not upgrade. Otherwise `b` upgrades to a child `k` of `r` with `P_1(k) = r` (`k = q` at 507 of 529 frames of the three untopped sets; `c₀` is the last counted child of `r`), and `v(b) ≤ v(k) ≤ v(c₀) ≤ v(c)`. The field needs the chain: at the last counted child of an arbitrary column the inequality fails at 3,257 frames of the three untopped sets (the smallest has 12 columns; see the points of [c1-lev-t](../README.md)).
- The field `B_M < arg_T(b)` is asked at few frames: 1 in `descA_unt`, 1 in `descA_l15`, 34 in `std_b`. At the other `tt` frames with both arguments high, `pre` is empty, and there the field is proved (`B = 0`, `CL_T(b) = CL_M(b) ≠ []`). The 19-column example of `descA_unt` is in the points of [c1-lev-t](../README.md) (`r = 0`, `CL_M(r) = [1, 7]`, the frame `(0, 7)` rewrites with both arguments high). No general reason for the field is known.
