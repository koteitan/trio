[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# keep-upg

a frame that keeps the argument of a counted child at the subscript of the column is the frame of a child that upgrades to the column (`KeepUpg`)

Status: 🚨 open

## Lemma

Let `M ≠ SRO` be a standard matrix with its valuation (a step context `StepCtx3 M ρ rk`), `i` a column, `c` a counted child of `i`, and `B` the state before `c` (`preState M ρ i L` for `children M i = L ++ c :: R`). If `o(c) = ψ_{v(i)}(y)` with `y ≠ 0`, `B < y`, and `y` has no summand below `Ω_{v(i)+1}`, then `c` upgrades to `i` (`upg M c = some i`).

The parent also follows from the statement in which the values are compared directly (`EqUpg`): a counted child `c` of `i` with `o(c) = o(i)` upgrades to `i`. Either of the two statements is enough.

Lean: `KeepUpg`, `HKeepUpg`, `qnUpgR_of_keep`, `hQNRes6_of_keep`, `hQN_of_keep`, `qnInputs_of_clean_keep`, `expOut1_of_keep`, `EqUpg`, `HEqUpg`, `qnUpgR_of_eq`, `hQN_of_eq`, `keep_of_eq`, `eq_of_keep`, `eqUpg_last_of_keep` (`V3AT1QnKeep.lean`); the narrowed form `KeepShapeR`, `HKeepShapeR`, `upg_of_shape`, `keepUpg_of_shape`, `keepShape_of_R`, `keepUpg_of_shapeR`, `hKeepUpg_of_shapeR` (`V3KeepUpgS.lean`, namespace `Ytosk.AT1`)

Narrowed (2026-11-20): it suffices that a keep frame has `e1(i) ≤ e1(c)` and row 2 of `i` equal to `1` (`KeepShapeR`); `HKeepShapeR` gives `HKeepUpg` (`hKeepUpg_of_shapeR`).

## Tree

No children. This lemma is a leaf.

## Points

- **Reduced (2026-11-20, codex task 30; checked here; `V3KeepUpgS.lean`, axioms `propext`, `Classical.choice`, `Quot.sound`).** The structural part is proved: `upg_of_shape` — a child `c` of `i` with `e1(c) = e1(i)`, row 2 of `c` zero, row 2 of `i` one, and `c + 1` a column with row 0 above that of `i`, upgrades to `i` (from `SInvX` and `RowJ`: if `P_0(i)` had the row 1 of `i`, `i` would be its bump child and `BumpLeaf` would make `c` the last column of that subtree; so `P_1(i) = P_0(i)`, its row 2 is zero by `Z1C`, and `upg` returns `i`). At a keep frame the rest follows from the values (`keepShape_of_R`): `v(c) = v(i)` from `o(c) = ψ_{v(i)}(y)`; `e1(c) ≤ e1(i)` by `v_par1_lt`; row 2 of `c` zero because `c` is counted; `c` has a counted child because `y ≠ 0`, so `c + 1` is its child. What is left is `KeepShapeR`: `e1(i) ≤ e1(c)` and row 2 of `i` equal to `1`. It follows from the measured statement (every measured keep frame has `c` upgrading to `i`, and `upg_spec` gives both).
- The hypothesis says that the frame of `c` at `i` rewrites, that the subscript of `o(c)` is `v(i)` (so `v(c) = v(i)`), and that the new state is `y` itself (the second case of `step_cases`). Such a frame is called a keep frame below. If `c` is the last counted child, a keep frame gives `o(i) = o(c)`.
- This statement is stronger than the parent `qn-upg-parent`: it is about every frame of every standard matrix, not only about the frame of `r` at `P_0(r)` at a source with `q ≠ r`. The parent follows from it (`qnUpgR_of_keep`, `V3AT1QnKeep.lean`, green, axioms `propext`, `Classical.choice`, `Quot.sound`): the hypothesis of `QnUpgR` makes the frame of `r` at `p = P_0(r)` a keep frame. In the proof: the counted child of `p` in `D` is `r` (a later child of `p` is not counted, and `r` has row 2 zero because it is a row-1 parent, `no_par1_of_e2`); the frame keeps the argument `br` (the other case of `step_cases` gives `br` a last summand of cofinality `ω`); `v(p) = v(r)`.
- `hQN_of_keep`: `HQNInputsV3` from `HFrameV3`, `HKeepUpg` (this statement at every step context) and `HQNBadV3` (the four fields `vlt`, `window`, `rest`, `carry`, asked only when there is a bad call at the seed). `qnInputs_of_clean_keep`: at a source without bad calls at the seed, the bundle from `HFrameV3` and `KeepUpg M ρ`. `hQN_of_keep7`, `hQN_of_eq7` (`V3AT1QnVlt.lean`): the same with the three fields `window`, `rest`, `carry` only (`vlt` is proved).
- `qnUpgR_of_eq`: `QnUpgR` from `EqUpg`, in a few lines: `r` is a counted child of `P_0(r)` because its row 2 is zero, and the hypothesis of `QnUpgR` is `o(P_0 r) = o(r)`. `hQN_of_eq` is `hQN_of_keep` with `HEqUpg`. At the last counted child `c` of `i` the two hypotheses are the same: `o(i) = o(c)` holds exactly when the frame is a keep frame (`keep_of_eq`: the other case of `step_cases` would make `y` contain `ψ_s(y)`; `eq_of_keep`). So `KeepUpg` gives the statement of `EqUpg` at the last counted children (`eqUpg_last_of_keep`), and the statement at the last counted children is all that the parent uses (the frame of `r` at `P_0(r)` is one). `KeepUpg` says more at the keep frames whose child is not the last counted child (425,409 measured); `EqUpg` says more at the frames with `o(i) = o(c)` whose child is not the last counted child (none measured: the rows on the last counted child and on `o(i) = o(c)` in the table below have the same numbers).
- If this statement turns out to be false at some standard matrix, the parent stays open in its own form (`QnUpgR`, asked only at a source with a W-candidate).
- Measured (`../../probe_fcu.py`; every frame of every matrix, not only sources), 0 exceptions:

  | | capped sample (`../../probe_fcu_cap6000.log`: first 6,000 matrices of each of the 79 sets below 100 MB) | the 79 sets, whole (`../../probe_fcu_small_full.log`) |
  |---|---|---|
  | standard matrices below SRO | 352,921 | 5,142,112 |
  | frames (counted children) | 8,080,203 | 93,427,269 |
  | keep frames | 693,305 | 7,602,018 |
  | keep frames where `c` upgrades to `i` | 693,305 | 7,602,018 |
  | keep frames at the first counted child | 693,305 | 7,602,018 |
  | keep frames at the last counted child | 672,822 | 7,176,609 |
  | frames with `o(i) = o(c)` | 672,822 | 7,176,609 |
  | frames with `o(i) = o(c)` where `c` upgrades to `i` | 672,822 | 7,176,609 |

  So in the sample a keep frame occurs only at the first counted child, and `o(i) = o(c)` holds exactly at the keep frames whose child is also the last counted child. Smallest keep frame: `(0,0,0)(1,1,1)(2,1,0)(3,2,0)`, `i = 1`, `c = 2`.
- The seven sets above 100 MB, the first 300,000 matrices of each (`../../probe_fcu_big_cap300000.log`; an earlier run on the first 20,000 of each is `../../probe_fcu_big_cap20000.log`): 1,974,270 standard matrices below SRO, 49,540,163 frames, 3,199,835 keep frames, every one at the first counted child and with `c` upgrading to `i`; 3,088,231 of them at the last counted child, and 3,088,231 frames with `o(i) = o(c)`. 0 exceptions.
- No hypothesis can be dropped alone, and the converse is false (`../../probe_fcu2.py`, `../../probe_fcu2_cap6000.log`, the capped sample). Among the frames with `v(c) = v(i)`: with `y ≠ 0`, `B < y` and a nonzero part of `y` below `Ω_{v(i)+1}`, `c` does not upgrade to `i` in 145,671 of 253,320 frames; with `y ≠ 0`, no such part and `B ≥ y`, in 37,996 of 40,176 frames (all at later counted children); with `y = 0`, in 470,245 of 499,333 frames. Of the 833,244 frames whose counted child upgrades to the column, 693,305 are keep frames and 139,939 are not (smallest: `(0,0,0)(1,1,1)(2,1,0)(3,1,0)`, `i = 1`, `c = 2`); in all of them `v(c) = v(i)`.
- False without standardness, and not a consequence of the invariants (the evaluator and the audit program `tmp/wf/WfInvX/audit.py` run on single matrices; `bms -s` for standardness). `M10 = (0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,1,0)(5,1,0)(4,0,0)(5,1,0)(6,1,0)(5,1,0)` is not standard (`bms -s` returns 0; its prefix of length 9 is standard). The counted children of the column 3 are 4 and 6. At `i = 3`, `c = 6` the state is `B = ψ_1(Ω_1)` and `o(6) = ψ_0(y)` with `y = ψ_1(Ω_1) + Ω_1`: a keep frame at the second counted child, `o(3) = o(6)`, and the column 6 does not upgrade (its row 1 is 0). The audit reports 0 failures in every field at `M10` and at each of its prefixes: the structural fields `R0P`, `R1S`, `Z2`, `R12`, `R01`, `E00`, `SibDec`, `Z1C`, `BumpE2`, `BumpLeaf`, `UAT`, `UAB`, `RowJ`, and the value fields of `Inv3V2` (at `M10` the fields with at least one case are `cons`, `good`, `rank`, `vs`, `fc`, `fo`, `kd`, `td`, `ph`, `tp1`, `tplow`, `rootS`, `rootP`; the fields of `Inv3V3` follow from those of `Inv3V2`). `S1` holds too (checked directly). With one more column, `M11 = M10 + (6,1,0)` (not standard), the matrix is a source with `q ≠ r` (`r = 6`, `x = 10`): the column 1 is a W-candidate, `p = P_0(r) = 3` is in `D`, `o(p) = o(r) = ψ_0(ψ_1(Ω_1)·2)`, and `r` does not upgrade; the audit again reports 0 failures at `M11`. So `KeepUpg`, `EqUpg` and `QnUpgR` do not follow from `SInvX`, `RowJ`, `S1` and the value fields of the invariant at the matrix and at its prefixes: a proof has to use standardness through a further invariant. `DropV3` was not checked at these matrices. In the standard prefix of length 9 the same frame has `y = ψ_1(Ω_1) = B`, so it does not rewrite; in `M10`, `y = B + Ω_1`, which is the first alternative of `PH3cG`. The two non-standard matrices of the parent README have a keep frame at an only child `r` of `k = P_0(r)`, and `r` does not upgrade to `k`; in the audit the first of them fails `fc3` at that frame and the second has 0 failures.
- The structure of a keep frame, from the conclusion: `upg M c = some i` means `i = (e_0(m) + 1, e_1(c), 1)` with `m = P_1(c) = P_1(i) = P_0(i)`, row 2 of `m` zero, row 2 of `c` zero, and `c + 1` a column with row 0 above that of `i` (`upg_spec`, `upg_facts`).
- Structural counts on standard matrices, no evaluation (`../../probe_flat.py`, `../../probe_flat2.py`; logs `../../probe_flat_small_full.log`, `../../probe_flat2_small_full.log`: the 79 sets, whole, 5,142,112 standard matrices below SRO). Counted: the columns `c` with row 2 zero, a row-0 parent `p` with `e_1(p) ≥ e_1(c)`, and a child whose row 1 is `e_1(c) + 1` (at a source with `q ≠ r` the column `r` has such a child, the child on the way to `x`).

  | `e_1(p)` and `e_1(c)` | row 2 of `p` | `c` is | `c` upgrades to `p` | to another ancestor | does not upgrade |
  |---|---|---|---|---|---|
  | equal | 1 | the first child | 5,616,145 | 0 | 0 |
  | equal | 1 | a later child | 2,578,425 | 0 | 0 |
  | equal | 0 | the first child | 0 | 0 | 0 |
  | equal | 0 | a later child | 0 | 134,703 | 657,689 |
  | `e_1(p) > e_1(c)` | 1 | the first child | 0 | 2,659,827 | 5,230,317 |
  | `e_1(p) > e_1(c)` | 1 | a later child | 0 | 288,560 | 639,302 |
  | `e_1(p) > e_1(c)` | 0 | the first child | 0 | 1,780,815 | 3,105,618 |
  | `e_1(p) > e_1(c)` | 0 | a later child | 0 | 72,579 | 501,737 |

  In the same matrices no column `(a, b, 0)` has a child `(a + 1, b, 1)` (0 cases). Smallest examples: `(0,0,0)(1,1,1)(1,0,0)(2,1,0)` (`p = 0`, `c = 2`: equal row 1, row 2 of `p` zero, later child, no upgrade); `(0,0,0)(1,1,1)(2,1,0)(3,2,0)(3,1,0)(4,2,0)` (`p = 2`, `c = 4`: the same with an upgrade to the ancestor 1).
- What the counts say about a proof at a source (`c = r`, `p = P_0(r)`, `v(p) = v(r)`): `e_1(p) < e_1(r)` is excluded by `v_par1_lt` (`P_1(r) = p`). With `e_1(p) = e_1(r)` and row 2 of `p` one, `r` upgrades to `p` in every counted case; a structural proof of this needs `P_1(p) = P_0(p)`, which follows from `RowJ`, `BumpLeaf` and the fact that no `(a, b, 0)` has a child `(a + 1, b, 1)`; this last fact is measured only. The other rows of the table are not empty, so there the keep frame has to be excluded by the values.
- Reasoning about the fields of `Inv3V3` (not checked in Lean): if `c` is the first counted child, `FC3` gives `v(i) ≠ 0` and `last v(i) ≠ 1`; then `e_1(c) ≠ 0`, and a column with row 2 zero whose `v` does not end with 1 upgrades to some column. `FC3` does not say that the target is `i` (the second non-standard matrix of the parent README satisfies the conclusion of `FC3` at that frame). For a later counted child, `PH3cG` leaves the cases `y = B + R` (`R ≠ 0`) and `B` a cut of `y`. By the example `M10` above, no combination of the audited fields gives "a keep frame is at the first counted child".
- A proof was not attempted. The statement has the form of the fields of `Inv3V3` (a condition at every frame, like `FC3`), so one route is to carry it as a further field through the steps (the expansions of the three types and the drop). For the step `t = 1`, `q ≠ r` without bad calls, where the valuation of `M[n]` is the glue, the places to look at are (reasoning only, nothing checked): a frame before `r` whose child is not in `D` is unchanged; at a frame whose child is in `D` the subscript and the state are unchanged and the argument `y` becomes `y[ζ]`, so a keep frame of `M[n]` there has to be traced back to a keep frame of `M`; the frames inside the copies are shifted frames of `M[n-1]`; the frames at the copy roots are new. The other route is the case analysis above; it needs new structural lemmas and a statement on the values for the remaining rows of the table, and the examples above show that the audited fields give neither.
