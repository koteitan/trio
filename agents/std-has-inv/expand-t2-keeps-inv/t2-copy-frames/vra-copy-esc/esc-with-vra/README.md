[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# esc-with-vra

the levels of the copy columns, with `VSmallRAll` of `M[n − 1]` as a hypothesis (`T2VRACopyEsc4`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

`N = M[n]`, `P = M[n − 1]` (`n ≥ 2`, both with `Good3`), and `P` satisfies `VSmallRAll`. Let `i ≥ r` be a column of `P`, and take a frame of the copy column `i + L` in `N` (`CL N (i + L) = Lc ++ c :: R`, `o_N(c) = ψ_s(y)`) where the trigger holds and the high part of `y` is nonzero. Let `u` be a level of `i + L` in `N` with `¬ v_N(i + L) < u`, and `g` a component of `s` at `u` that escapes the three bounds of `QVRAt` (`Ω_s < g`, `pre < g`, and `g` not below any component of `v_N(i + L)` at `u`). Then one of:

1. `u` is a level of `i` in `P`, and `u ≤ V` if `i` is guarded (a descendant of `r` in row 1 in `P`);
2. `i` is guarded and `u = f(u′)` for a level `u′ > V` of `i` in `P` (`f = shf V V′`, `V = v_P(r)`, `V′ = v_N(r + L)`).

Lean: `T2VRACopyEsc4`, `t2VRACopyEsc4_of_3`, `copyFrame_VRA_high`, `vsmallRAll_expand_t2V3U4`, `hN_of_in4`, `hN_res6`, `inv3V3_resCpF4` (`V3ACpFEsc4.lean`); `comps_sh_fwd`, `qVRAt_sh_high` (`V3ACpFHigh.lean`); the intermediate form `T2VRACopyEsc3`, `t2VRACopyEsc3_of_2`, `vsmallRAll_expand_t2V3U3` (`V3ACpFCopyEsc3.lean`); the split `t2VRACopyEsc4_of_lev`, `hE4_of_lev` (`V3ACpFEscLev.lean`), `t2VRACopyEsc4_of_lev3`, `hE4_of_lev3`, `inv3V3_resCpF7` (`V3ACpFVpKG.lean`)

## Tree

- 🚨 [copy-levels](copy-levels/README.md) — every level of a copy column is a level of the source column, the image of one above `V`, or `V′` (`T2VRACopyLev3`)
- 🟡 [copy-level-vp](copy-level-vp/README.md) — at the level `V′` of a guarded copy column the frame satisfies the condition of `VSmallRAll` (`T2VRACopyVp`)

Depends on (not a child): [kag-prefix](../../kag-prefix/README.md)

## Points

- Three forms, each weaker than the one before: `T2VRACopyEsc2` (the hypothesis `hCopy` of the top theorem), `T2VRACopyEsc3` (with `VSmallRAll P` as a hypothesis, and `u ≤ V` asked only at the guarded columns: this is what `copyFrame_VRA` reads), and `T2VRACopyEsc4` (with alternative 2). `t2VRACopyEsc3_of_2`, `t2VRACopyEsc4_of_3`. The user of the last form is `vsmallRAll_expand_t2V3U4`; with it the input `hN` of the engines and the invariant follow (`hN_of_in4`, `hN_res6`, `inv3V3_resCpF4`).
- Alternative 2 is accepted because of a term lemma, proved (`qVRAt_sh_high`, axioms `propext`, `Quot.sound`): for standard `V < V′`, a standard `a ≥ V` and a standard level `u′ > V`, `QVRAt a Lv cv u′` gives `QVRAt (f a) (sh Lv) (sh cv) (f u′)`, with no frame condition. The components of `f(s) = V′ + sh(s − V)` at the level `f(u′) ≥ V′` are images under `sh` of components of `s − V` at `u′` (`comps_sh`; `V′` has no component at a level `≥ V′`), and a component of `a` at `u′ > V` is a component of `a − V` and goes to a component of `sh(a − V)` at `f(u′)` (`comps_sh_fwd`). `copyFrame_VRA_high` is the same statement at a guarded copy frame.
  - The lemma does not cover `u′ = V`: a summand of `a − V` with the subscript `V` is not shifted, and its components are not visible at the level `V′ = f(V)`.
  - Before the proof the statement was tested for terms (`term_high.py`): 300,000 random tuples of standard terms (subterm sizes up to 6, sums of them), 59,398 pairs (tuple, level) that satisfy `QVRAt` at `u′` (22,938 with `u′ = V`), 7,765 of them with a component at `f(u′)`: 0 failures.
- Measured: the premise never holds (see the parent: 1,107,221 components, none escapes), so there are 0 failures and 0 cases.
- The cases of the conclusion, measured with `probe_esc4.py` on capped samples of the 79 sets below 100 MB (600 matrices of type `t = 2` per set, `n = 2, 3`; `esc4_small_cap600.log`), for the pairs (frame, level) with a component of `s` at the level:
  - alternative 1 holds: 45,548 pairs at guarded columns, 12,246 at unguarded columns;
  - alternative 2 holds: 8,309 pairs (all at guarded columns);
  - neither holds: 2,450 pairs, all at guarded columns with `u = V′` (12,008 components, none escapes). Smallest example: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,0,0)(4,2,0)(5,3,1)(6,3,1)(7,1,0)(1,1,1)`, `n = 2`, column 5 of `M[1]`, `V = 0`, `V′ = 1`.
  - At an unguarded column every level of the copy is a level of the source column.
- The statement follows, proved in Lean (`t2VRACopyEsc4_of_lev3`, `hE4_of_lev3`), from the correspondence of the levels with no mention of components (copy-levels: every level `u ≤ v_N(i + L)` of `i + L` in `N` is of the form 1, of the form 2, or `V′` with `V` a level of the source column; 184,452 pairs (frame, level) in the sample, with or without a component, 0 exceptions) and `T2VRAK KG2T` (kag-prefix). In the third case `KG2T` at the level `V` gives `QVRAt` of the frame of `N` at the level `V′` (`qVRAt_sh_Vp`, copy-level-vp), which contradicts the premise of `T2VRACopyEsc4`. `inv3V3_resCpF7` is the induction with the leaves `FDInLow2`, `T2VRACDomT`, `T2VRASeedCLast2`, `T2VRACopyLev3` and `KG2T`.
