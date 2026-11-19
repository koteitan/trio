[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-top-nokid

case C1: a topped last counted child `c₀` of `r` in `M.take x` has no counted child (`C1TopNoKid`)

Status: 🚨 open

## Lemma

Case C1 (`q = P_0(x) ≠ r`, `q` not the last counted child of `r`, `upg M (x − 1) = none`), `T = M.take x`. If `CL_T(r) = Lc ++ [c₀]` and `c₀` is topped in `T` (its last child is its bump child), then `CL_T(c₀) = []`.

Lean: `C1TopNoKid`, used by `c1Lit_top`, `c1Lit_of` (`V3C1Lit.lean`).

## Tree

No children. This lemma is a leaf.

## Points

- Measured (`../probe_c0kids.py`, `../c0kids_ext1x_t2.log`, `../c0kids_expP_t2_C.log`, `../c0kids_graft_family.log`): at all 99,409 topped `c₀` of the C1 matrices of `tmp/claude/ext1x_t2.pkl`, `tmp/claude/expP_t2_C.pkl` and the grafted family, every child of `c₀` in `T` is a bump child (so none is counted), `col c₀ = col q`, and the children of `q` before `x` are bump children or there are none. A proof could go through the stronger form "every child of a topped `c₀` is a bump child".
- On the whole `tmp/claude/expP_t2.pkl` (`../untop_shape_expP_t2.log`, `../probe_untop_shape.py`) the C1 matrices are the same 92,388 as in `expP_t2_C`, and `C1TopNoKid` holds at all 92,346 topped `c₀`.
- Why it is needed: with no counted child, `o_T(c₀) = Ω_{v_T(c₀)}` and the frame of `r` at `c₀` does not rewrite, so `X₁` ends with the summand `o_T(c₀)` and keeps its components (`../probe_x1tail.py`).
- No proof was attempted.
