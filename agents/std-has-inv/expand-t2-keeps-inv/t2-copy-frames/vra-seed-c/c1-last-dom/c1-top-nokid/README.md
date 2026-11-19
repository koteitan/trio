[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-top-nokid

case C1: a topped last counted child `c₀` of `r` in `M.take x` has no counted child (`C1TopNoKid`)

Status: ✅ proved

## Lemma

Case C1 (`q = P_0(x) ≠ r`, `q` not the last counted child of `r`, `upg M (x − 1) = none`), `T = M.take x`. If `CL_T(r) = Lc ++ [c₀]` and `c₀` is topped in `T` (its last child is its bump child), then `CL_T(c₀) = []`.

Lean: `C1TopNoKid`, used by `c1Lit_top`, `c1Lit_of` (`V3C1Lit.lean`). Proved: `cl_nil_of_topped`, `c1TopNoKid_holds` (`V3C1NoKid.lean`).

## Tree

No children. This lemma is a leaf.

## Points

- **Proved (2026-11-20, codex task 22; checked here; `V3C1NoKid.lean`, axioms `propext`, `Classical.choice`, `Quot.sound`).** No C1 premise is needed: in any prefix `M.take k` of a matrix with `R0P`, `Z2`, `SibDec`, `Z1C`, `BumpE2` (fields of `Inv3W`), every child of a topped column `c` is a bump child (`cl_nil_of_topped`). The last child is `bump c = (e0(c) + 1, e1(c), 1)`, so `e2(c) = 1` (`BumpE2`); every child `d` has `e0(d) = e0(c) + 1` (`R0P`), `e1(d) ≤ e1(c)` (`Z1C`, below SRO), `e2(d) ≤ 1` (`Z2`), and `col d ≥ bump c` (`SibDec`), so `col d = bump c`. `c1TopNoKid_holds` takes only `Inv3W`. The top theorems `translation_order_res42`, `translation_surj_res52` and then `res43`, `res53` (`V3TopC1LU.lean`) no longer have `hNK`.
- Measured (`../probe_c0kids.py`, `../c0kids_ext1x_t2.log`, `../c0kids_expP_t2_C.log`, `../c0kids_graft_family.log`): at all 99,409 topped `c₀` of the C1 matrices of `tmp/claude/ext1x_t2.pkl`, `tmp/claude/expP_t2_C.pkl` and the grafted family, every child of `c₀` in `T` is a bump child (so none is counted), `col c₀ = col q`, and the children of `q` before `x` are bump children or there are none. A proof could go through the stronger form "every child of a topped `c₀` is a bump child".
- On the whole `tmp/claude/expP_t2.pkl` (`../untop_shape_expP_t2.log`, `../probe_untop_shape.py`) the C1 matrices are the same 92,388 as in `expP_t2_C`, and `C1TopNoKid` holds at all 92,346 topped `c₀`.
- Why it is needed: with no counted child, `o_T(c₀) = Ω_{v_T(c₀)}` and the frame of `r` at `c₀` does not rewrite, so `X₁` ends with the summand `o_T(c₀)` and keeps its components (`../probe_x1tail.py`).
