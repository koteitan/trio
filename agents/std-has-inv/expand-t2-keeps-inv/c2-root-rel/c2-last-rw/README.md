[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-last-rw

case C2: the state after `c0` when the frame of `c0` at `r` rewrites in `M` and the high part changes (`C2LastRwHi`)

Status: 🚨 open

## Lemma

Case C2, `n ≥ 2`, `σ` a valuation of `N = M[n]` with `Good3`, `CL M r = Lc0 ++ [c0]`, `V = v_M(r)`, `B = spArg(V, 0, Σ_{d ∈ Lc0} o_M(d))`, `o_M(c0) = ψ_s(y)`, `o_N(c0) = ψ_s'(y')`. Write `hi(t)`, `lo(t)` for the split of `t` at `Ω_{s+1}` (`t = hi(t) + lo(t)`, the summands of `hi(t)` are `≥ Ω_{s+1}`). If the frame of `c0` rewrites in `M` (`B < y` and `Ω_V < ψ_s(y)`) and `hi(y') ≠ hi(y)`, then

`step(V, B, s', y')` is equal to, or `◁`, `step(V, B, s, y)`.

This is `T2C2RootRel4` restricted to the matrices where the last frame of `r` rewrites and the high part of the argument of `o(c0)` changes. `C2LastRw` is the same statement without the condition `hi(y') ≠ hi(y)`; `c2LastRw_of_hi` proves it from `C2LastRwHi`.

Lean: `C2LastRwHi`, `C2LastRw`, `lhdE_step_same_hi`, `c2LastRw_of_hi`, `hRw_of_hi`, `hC2R4_of_rwHi`, `C2NoCross`, `argRel_subtree`, `c2LastRwHi_of_noCross`, `hHi_of_noCross` (`V3AC2Root.lean`, namespace `Ytosk.AC2`); `hC2R4_of_below_hi` (`V3AC2Kids.lean`)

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
- A sufficient condition, proved (`c2LastRwHi_of_noCross`, green): `C2LastRwHi` follows from `C2NoCross` (and `C2LastShape`, which holds from `T2BelowAtV3U2`). `C2NoCross M ρ r L q` has two fields. (1) Every column `i` in the subtree of `c0` has the frame shape `FrameShape M N ρ σ i` (the same children; or the last counted child lowered by `◁`; or no counted child), that is, not a bad-parent shape. (2) No crossing: at the frame of `c0` at `r` and at the frame of the last counted child of every column of the subtree of `c0`, if the frame rewrites in `M` and the high parts of the arguments of the child in `N` and in `M` differ, then both arguments have no low part and the frame rewrites in `N`. It is a sufficient condition, not a consequence of `C2LastRwHi`.
- How `C2NoCross` gives the statement (`argRel_subtree`): by induction along the last counted children inside the subtree of `c0`, for a column `i` with `v_N(i) = v_M(i)` the argument of `o_N(i)` is equal to, or `◁`, the argument of `o_M(i)`. A frame that does not rewrite: `lhdE_step_nn'`. The same high part: `lhdE_step_same_hi`. Otherwise, by field 2, both states are the arguments of the child (`H(s, t) = t` when `lo(t) = 0`): the statement one level down.
- `C2NoCross` measured with 0 failures in its Lean form (`probe_nocross.py`, log `probe_nocross.log`; 4,959 C2 matrices, `n = 2, 3`, 9,918 pairs): field 1 at 42,078 columns of the subtrees of `c0`; field 2 has 50 instances, 20 at the frame of `c0` at `r` and 30 inside the subtree. In the 20 instances of `C2LastRwHi` the frame one level down again rewrites with different high parts, so the induction is used with depth at least 2.
- The third generation of generated C2 matrices (`../gen_c2_s13.json`, 1,441 matrices, `n = 2, 3`, 2,882 pairs; logs `../probe_c2res_gen_s13.log`, `probe_nocross_s13.log`), 0 failures: `C2LastRw` 734 pairs, `C2LastRwHi` 18 pairs (again `lo = lo' = 0`, and the frame one level down rewrites with different high parts); `C2NoCross` field 1 at 12,428 columns, field 2 with 18 instances at the frame of `c0` at `r` and 18 inside the subtree.
- Grafted C2 matrices (`../graft_c2.py`, see `..`; set b: 4,885 matrices from bases with a rewriting frame of `c0`, among them 18 bases with an instance of `C2LastRwHi`; `n = 2, 3`, 9,770 pairs; logs `../probe_c2res_graft_b.log`, `probe_nocross_graft_b.log`), 0 failures: `C2LastRw` 7,214 pairs, `C2LastRwHi` 1,600 pairs (in all of them `lo = lo' = 0`, `y'` is equal to, or `◁`, `y`, and the frame one level down rewrites with different high parts); `C2NoCross` field 1 at 65,908 columns, field 2 with 1,600 instances at the frame of `c0` at `r` and 1,600 inside the subtree. Set a (9,471 matrices, 18,942 pairs; `probe_nocross_graft_a.log`): no rewriting frame of `c0`, field 1 at 56,826 columns, 0 failures. The grafts raise the number of measured instances of `C2LastRwHi` from 38 to 1,638.
- Field 2 is a statement of the type "the change of the last leaf does not switch a trigger" (`../../t2-seed-frames/qr-no-switch`): the term counterexample above is a summand that crosses `Ω_{s+1}`.
