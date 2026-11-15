[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-last-rw

case C2: the state after `c0` when the frame of `c0` at `r` rewrites in `M` and the high part changes (`C2LastRwHi`)

Status: 🚨 open

## Lemma

Case C2, `n ≥ 2`, `σ` a valuation of `N = M[n]` with `Good3`, `CL M r = Lc0 ++ [c0]`, `V = v_M(r)`, `B = spArg(V, 0, Σ_{d ∈ Lc0} o_M(d))`, `o_M(c0) = ψ_s(y)`, `o_N(c0) = ψ_s'(y')`. Write `hi(t)`, `lo(t)` for the split of `t` at `Ω_{s+1}` (`t = hi(t) + lo(t)`, the summands of `hi(t)` are `≥ Ω_{s+1}`). If the frame of `c0` rewrites in `M` (`B < y` and `Ω_V < ψ_s(y)`) and `hi(y') ≠ hi(y)`, then

`step(V, B, s', y')` is equal to, or `◁`, `step(V, B, s, y)`.

This is `T2C2RootRel4` restricted to the matrices where the last frame of `r` rewrites and the high part of the argument of `o(c0)` changes. `C2LastRw` is the same statement without the condition `hi(y') ≠ hi(y)`; `c2LastRw_of_hi` proves it from `C2LastRwHi`.

Lean: `C2LastRwHi`, `C2LastRw`, `lhdE_step_same_hi`, `c2LastRw_of_hi`, `hRw_of_hi`, `hC2R4_of_rwHi` (`V3AC2Root.lean`, namespace `Ytosk.AC2`); `hC2R4_of_below_hi` (`V3AC2Kids.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Proved (`lhdE_step_same_hi`, a statement about terms; green, axioms `propext`, `Quot.sound`): if the old child `ψ_s(y)` rewrites at the state `B` (whose summands are `≥ ψ_s(y)`), the new child `ψ_s'(y')` is equal to, or `◁`, the old one, and `hi(y') = hi(y)`, then `step(a, B, s', y')` is equal to, or `◁`, `step(a, B, s, y)`. Both states are `hi + (the child, if lo ≠ 0)` (`H_eq`), also when only the old child rewrites (then `B = hi = y'`, by `B_le_hi`), and `lhdE_app`, `lhdE_prefix` apply. So only the pairs with `hi(y') ≠ hi(y)` are left.
- Measured with 0 failures (`../probe_c2res.py`, exact `◁`; logs `../probe_c2res_86sets.log`, `../probe_c2res_gen.log`):
  - `C2LastRw`: 516 rewriting pairs `(M, n)` among the 2,462 C2 matrices of the 86 sets (`n = 2, 3, 4`), 576 among 3,001 generated C2 matrices (`n = 2, 3`; `../gen_c2_s11.json`, `../gen_c2_s12.json` and the sets of the `../../c2-kids` agent).
  - `C2LastRwHi`: 20 pairs, all in the generated sets. The 86 sets contain no instance (there `hi(y) = hi(y') = 0`).
- In every measured rewriting pair the frame also rewrites in `N`, `s' = s`, and the state before is `B = 0` (`Lc0 = []`). No rewriting frame with `B ≠ 0` was measured.
- Classes of the measured rewriting pairs: `hi = hi' = 0` with `lo, lo' ≠ 0` (516 + 534); `hi = hi' ≠ 0` with `lo, lo' ≠ 0` (22); `hi ≠ hi'` with `lo = lo' = 0` (20, the instances of `C2LastRwHi`). In these 20 the two states are `y'` and `y` themselves (`H(s, t) = t` when `lo(t) = 0`), `y'` is equal to, or `◁`, `y`, and the frame of the last counted child of `c0` rewrites in `M`.
- For terms alone the statement does not follow from `ψ_s(y') ◁ ψ_s(y)`: with `s = 0`, `y' = Ω_1 + 1`, `y = Ω_1·2` the children are related and `H(s, y') = Ω_1 + ψ_0(Ω_1 + 1)` is not `◁` `H(s, y) = Ω_1·2` (exact decision of `◁`). There `hi ≠ hi'` and `lo' ≠ 0`: a summand of the argument has moved from the high part to the low part. This class was not measured on C2 matrices.
- The relation of the arguments is not a general property of the columns below `x` (`probe_arglevel.py`, log `probe_arglevel.log`: 15,000 steps of type `t = 2` from 6 sets, `n = 2`, 125,188 columns `i < x` whose `o` changes with the same `v`, the seed column and `q` excluded). For the ancestors of `x` (the change comes through the seed) the argument of `o_N(i)` is not `◁` the argument of `o_M(i)` in 4,099 of 115,612 cases; smallest: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(3,2,1)`, column 4. For the columns off the path to `x` (the change comes through an upgrade, as for `c0` in the case C2) it holds in all 9,576 cases, 440 of them with a rewriting last frame. `ψ_s(y_N) ◁ ψ_s(y_M)` holds in all 125,188.
- Under `ψ_V` no residual is needed. Proved (`t2C2Root_psi_of`, green): from `T2C2Kids` and `C2LastShape`, `ψ_V(step(V, B, s', y'))` is equal to, or `◁`, `ψ_V(step(V, B, s, y))` in all cases, the rewriting one included (`node_lhdD`, with `FrameDom` of the frame in `M`). The user of `T2C2RootRel4` (`seedFO_C2_of`) needs only that `ψ_V(state)` is standard, but the hypothesis `hC2R4` of the top theorem asks the relation of the arguments, which is stronger. The engine below `x` gets the standard form of a parent from `RClaimU` of the child (`node_ot_hard`), which it does not export for `c0`.
- Route, not carried out. In the measured instances `lo(y) = lo(y') = 0` and both frames rewrite, so the states are the arguments `y'`, `y` of `o(c0)`: the same statement one level down, at the frame of the last counted child `c` of `c0`. `frameShape_below` gives the shape of that frame (`c0` is not a seed column), and at that frame `lhdE_step_nn'` (no rewriting) and `lhdE_step_same_hi` (same high part) apply again. What is left at each level is a rewriting frame where a summand crosses `Ω_{s+1}`; excluding it is a statement of the type "the change of the last leaf does not switch a trigger" (`../../t2-seed-frames/qr-no-switch`).
