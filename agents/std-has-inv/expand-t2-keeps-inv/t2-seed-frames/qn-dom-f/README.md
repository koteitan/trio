[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-dom-f

case qn: the components of `s′ = v_N(q)` are dominated (`T2SeedQNDomF`)

Status: 🚨 open

## Lemma

Case qn: `P_0(x) = q ≠ r`, `CL M r = Lc ++ [q]`, `Lc ≠ []`. Let `V = v(r)`, `B = t2B V ρ Lc` (the state before `q`) and `s′ = qnS M ρ r L q` (the new `v` of `q`). For every level `u` with `¬ V < u` and every component `g` of `s′` at `u`:

`g = 0`, or `g ≤ B`, or `g ≤ Ω_{s′}`, or `g ≤ d` for a component `d` of `B` at `u`, or `g ≤ d` for a component `d` of `V` at `u`.

**In this form the statement is false** on standard matrices of 25 and 26 columns (`Ytosk.AQN.CexF.not_t2SeedQNDomF`; the 26-column matrix of `../../t2-copy-frames/vra-qn-dom`), and the 17 order residuals of the top theorem cannot all hold (`Ytosk.AQN.Cex.res30_hyps_false`). See the first points.

A part that holds is proved with no open lemma (`t2SeedQNDomFW_holds`): at a cut `u ≤ V` that is at or above a level of `r`, `g ≤ B + Ω_{s′}`, or `g ≤ d` for a component `d` of `V` at `u`.

Lean: `T2SeedQNDomF` (`V3QNDomF.lean`), `t2SeedQNDom_ofF`; `V3AQNTerm.lean`, `V3AQNPath.lean`, `V3AQNCorner.lean`, `V3AQNLow.lean`, `V3AQNUntrigF.lean`, `V3AQNWeak.lean`, `V3AQNCex.lean`, `V3AQNCexQN.lean` (all in the namespace `Ytosk.AQN`)

## Tree

No children. This lemma is a leaf.

## Points

- **False** (`V3AQNCexQN.lean`, `CexF`). The matrix (25 columns):
  `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,1,0)(8,2,1)(5,0,0)(3,2,1)(4,2,1)(5,0,0)(6,1,1)(7,1,1)(8,1,0)(6,1,1)(7,1,1)(4,2,1)`.
  It is standard (`CexF.standard`), its valuation satisfies the evaluation equations (`CexF.cons`), and it is in the configuration qn (`CexF.config`): `x` = column 24, `r` = column 8 = `(2,1,0)`, `q` = column 16 = `(3,2,1)`, `Lc = [9]`. Here `V = ω`, the only level of `r` is `V`, and the cut is `u = 0`. `s′ = ψ_0(Ω_{Ω_{ω²}})`, and its component `g = Ω_{Ω_{ω²}}` at the cut `0` escapes the five bounds (`CexF.not_t2SeedQNDomF`). The step context `StepCtx3` is not proved for this matrix in Lean; by measurement the field `FrameClosed` (with the exact `FrameDom` of `tools/fdom_exact.py`) fails at the frame `(8, 16)` of the expansion `M[2]`, already at its standard prefix of length 33 (`cex_inv.py`).
- **False also at a cut that is a path level**: at the 26-column matrix `CexV.M` of `../../t2-copy-frames/vra-qn-dom` the component `B + Ω_ω` of `s′` at the level `0` escapes the five bounds as well (measured, `cex_check.py`).
- **Consequence for the whole tree** (`V3AQNCex.lean`): the field `VSmallRAll` of `Inv3V3` fails at a standard matrix of 33 columns, so the 17 order residuals of `translation_order_res30` are jointly inconsistent (`Cex.res30_hyps_false`). The details are in `../../t2-copy-frames/vra-qn-dom`. The fields of `Inv3V3` have to be changed before this lemma can be stated in a true form.
- How it was found: `graft3.py` (a `t = 1` expansion whose bad root lies above `r` puts an ascended copy of `r` with its children inside a bump child of `q`; then the column `bump(q)` is appended). From 124 bases of four sets: 3,692 standard matrices in the configuration qn; the statement fails at 2,286 of them (`graft3_ext1x_deep2_e3exp_expP_cap200.log`; all 4,793 standard matrices of the search are in `graft3_matrices.txt`). The expansions `M[2]` of exactly 2,286 of them violate `FrameClosed`, and the matrices themselves satisfy it (`graft_inv.py`, `graft3_inv_fields.log`). The 86 sets contain no such matrix: 0 failures there (`qn6_*.log`, `qn4_expPt2.log`).
- Fields of the statement and their users. One field (five bounds for each cut `u ≤ V` and each component). Its only user is `t2SeedQNDom_ofF` (`V3QNDomF.lean`), which with `T2VRAQNDom` gives `T2SeedQNDom`; that is used by `seed_frames_qn3V3` (`V3SeedVF.lean`) and `seed_frames_qn` (`V3T2SeedFr.lean`) for the frames of the seed columns `r`, `q` of `N = M[n]`: the first field through `frameDom_prefixB` (`FrameDom`, which asks for every cut `u ≤ V`), the second field at the level `V`.
- Notation: `S = 1 +` the bump terms of the children of `q` before `x`, so `s′ = V + ω^S`. A cut is a term `u ≤ V`; `comps u` depends on `u` only through the comparisons with the subscripts that occur. A level of `r` is `V` or a path level (`LevAt`).
- What is proved (shared with `../../t2-copy-frames/vra-qn-dom`, where the method is described). At a level `u_0` of `r`, every component of `ω^S` is `< B + Ω_{v(q)}` (`qn_omega_comp_lt`), and at a cut `u ≥ u_0`, `comps u ⊆ comps u_0`. So at the cuts at or above a level of `r` only the components `B + g′` (`B ≠ 0`, `g′ ≠ 0`) are left (`QNCornerF`), and at the other cuts only the components that are not `≤ Ω_{v(q)}` (`QNLowF`; narrowed to the components visible at no level of `r`, `QNLowF2`, `qnLowF_of2`): `t2SeedQNDomF_of_res`, `t2SeedQNDomF_of_res2`, `t2SeedQNDomF_of_res3`. Both remainders are where the statement fails: `QNCornerF2` at `CexV.M`, `QNLowF2` at `CexF.M` (measured, `graft3.py`).
- The two failures are different. At a cut at or above a level of `r` the component is `B + g′`, and the weak bound `g ≤ B + Ω_{s′}` holds (`t2SeedQNDomFW_holds`). At a cut below every level of `r` (`CexF`) the component is not below `B + Ω_{s′}` either; at the frame of `N = M[2]` it is below a component of the argument `y` of `o_N(q)`, which holds trivially because the last subscript of `y` starts with `s′` (`cex_weak.py`).
- On the 86 sets the low cuts have instances, all satisfied: 63 on the 79 sets below 100 MB (61 by `g ≤ B`, 2 by a component of `V`), 33 on expPt2 (25 by `g ≤ B`, 8 by a component of `B`). The smallest instance that needs a component of `B` (22 columns, expPt2): `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,0,0)(5,1,1)(6,1,1)(7,1,0)(4,0,0)(5,1,1)(2,2,1)(3,2,1)(4,0,0)(5,1,1)(6,1,1)(7,1,0)(4,0,0)(5,1,0)(3,2,1)`, `r` = column 4, `q` = column 13, `V = 1`, `u = 0`, `g` = the argument of `ω^S`, bounded by the argument of the bump term of the earlier sibling (column 5).
- `FDomU` (`V3AQNUntrigF.lean`): the five bounds for the subscript of the child at every frame of `M` with a nonempty state before the child, without a trigger premise. The statement is its instance at `(r, Lc, q)` up to the term lemmas (`t2SeedQNDomF_of_vqDomF`). False at `CexV.M` and `CexF.M` (`cex_check.py`, `qn7.py`).
- The first field of the older `T2SeedQNDom` was false; the counterexamples appeared only on expPt2 (the `t = 2` extensions of an expanded set). The present form passes expPt2 and fails on the grafted matrices above. Measure any new form on both.
- The drop (`DropV3`, `VSmallNew`, `PV2` at `q`) speaks about `v_{M.take x}(q) = V + ω^{W_T}`. That this is `s′` is not proved; what is proved is `ω^{W_T} ≤ ω^S` in the case `Lc = []` (`qn_take_t1`). Not used.
- Working files (in this directory): `qn1.py` (field by field), `qn2.py` (the hard components), `qn3.py` (the route through the ancestors), `qn4.py`, `qn5.py`, `qn6.py` (the remainders in their Lean forms; `qn6.py` is the current one), `qn7.py` (the untriggered forms at every frame), `graft_corner.py`, `graft2.py` (searches that found nothing), `graft3.py` (the search that found the counterexamples), `graft_min.py` (the shortest ones), `graft_inv.py` (the two fields on the grafted matrices), `cex_check.py`, `cex_inv.py`, `cex_weak.py` (checks of a counterexample), `gen_cex.py`, `gen_cex2.py` (generators of the Lean counterexamples), `qnshow.py` (the values of one matrix), `run_all.sh` (the chain over the 86 sets), and their logs.
