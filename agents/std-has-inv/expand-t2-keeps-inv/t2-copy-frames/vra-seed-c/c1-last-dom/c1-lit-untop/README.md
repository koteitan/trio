[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-lit-untop

case C1 with `c₀` not topped: the components of `qnS` at the levels of `r` in `M.take x` are components of `V` or of `X₁` (`C1LitU`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

Case C1, `T = M.take x`, `CL_T(r) = Lc ++ [c₀]` with `c₀` not topped in `T`, `V = v_M(r)`, `X₁ = t2X1 M r L τ`. For every level `u` of `r` in `T` with `u ≤ V` and every component `g` of `qnS` at `u`: `g` is a component of `V` at `u` or a component of `X₁` at `u`.

Lean: `C1LitU`, `c1Lit_of` (`V3C1Lit.lean`); the whole statement for all `c₀` is `C1Lit` (`V3ACpFSeedCLit.lean`).

## Tree

- 🚨 [c1-untop-shape](c1-untop-shape/README.md) — case C1 with `c₀` not topped: `q − 1` is the last child of `c₀` in `M.take x`, it is counted, and it upgrades to `q` (`C1UntopShape`)

## Points

- **Reduced (2026-11-19, codex task 21; checked here; `V3TopC1U.lean`, axioms `propext`, `Classical.choice`, `Quot.sound`)**: `c1LitU_of` proves `C1LitU` from the shape fact `C1UntopShape` (the child) and decP of the untopped case (`qnS < v_T(c₀)`, through `decPUntop_of_R` and `decPSibM_of_sibCol` from `HSibColV3`, a hypothesis that the top theorems already have). `v_T(q − 1) = v_T(q) = qnS`, `o_T(q − 1)` is the last summand of the argument of `o_T(c₀)`, the frame of `c₀` at `q − 1` does not rewrite (decP), and at the last step of `X₁` a rewrite keeps `o_T(c₀)` because the low part of its argument is not `0`. The top theorems `translation_order_res41`, `translation_surj_res51` take `C1UntopShape` in place of `C1LitU`.
- Measured: 261 matrices of C1 with `c₀` not topped on `tmp/claude/expP_t2_C.pkl` (42) and the grafted family (219), none on `ext1x_t2`; `C1Lit` holds at all of them (`../probe_c1.py`; `t2leaves_expP_t2_C.log` and `surj_graft.log` in `agents/std-has-inv`).
- The shape there (`../probe_c1path.py`, `../probe_x1tail.py`): `q − 1` is the last counted child of `c₀` and upgrades to `q`, so `v_T(q − 1) = v_T(q) = qnS` and `o_T(q − 1)` is the last summand of the argument of `o_T(c₀)`; the last counted child `d` of `c₀` has `P_1(d) ≠ c₀` and `v_T(d) ≤ v_T(c₀)`, so the frame of `r` at `c₀` rewrites with a cut that drops `o_T(d)` and keeps `o_T(c₀)` as the last summand of `X₁`. A proof along these lines is the case C of `c1Lit_top`, with these two shape facts.
- No proof was attempted.
