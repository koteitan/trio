[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# vra-qn-dom

case qn: the components of `s′ = v_N(q)` at the levels of `r` (`T2VRAQNDom`)

Status: 🚨 open

## Lemma

Case qn (`CL M r = Lc ++ [q]`, `q ≠ r`). Let `V = v(r)`, `B = t2B V ρ Lc`, `s′ = qnS M ρ r L q`. For every level `u` of `r` in `M` (`LevAt M ρ r u`) with `¬ V < u` and every component `g` of `s′` at `u`:

`g ≤ Ω_{s′}`, or `g ≤ B`, or `g ≤ d` for a component `d` of `V` at `u`.

**In this form the statement is false for `Lc ≠ []`** on a standard matrix of 26 columns (`Ytosk.AQN.CexV.not_t2VRAQNDom`), and the 17 order residuals of the top theorem cannot all hold (`Ytosk.AQN.Cex.res30_hyps_false`). See the first two points.

- For `Lc = []` the statement is proved with no open lemma: `t2VRAQNDom_nil`.
- A weaker form holds for every `Lc` and is proved with no open lemma (`T2VRAQNDomW`, `t2VRAQNDomW_holds`): `g ≤ B + Ω_{s′}`, or `g ≤ d` for a component `d` of `V` at `u`.

Lean: `T2VRAQNDom` (`V3T2VRASeed.lean`), `LevAt` (`V3T2VRA.lean`); `V3AQNTerm.lean`, `V3AQNPath.lean`, `V3AQNCorner.lean`, `V3AQNLow.lean`, `V3AQNUntrig.lean`, `V3AQNWeak.lean`, `V3AQNCex.lean`, `V3AQNCexQN.lean` (all in the namespace `Ytosk.AQN`)

## Tree

No children. This lemma is a leaf.

## Points

- **False for `Lc ≠ []`** (`V3AQNCexQN.lean`, `CexV`). The matrix (26 columns):
  `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,1,0)(5,2,1)(6,2,0)(7,3,0)(2,2,1)(3,2,1)(4,0,0)(5,1,1)(6,1,1)(7,1,0)(5,1,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,0)(11,3,0)(6,2,1)(3,2,1)`.
  It is standard (`CexV.standard`: reached from SRO by expansions), its valuation satisfies the evaluation equations (`CexV.cons`), and it is in the configuration qn (`CexV.config`): `x` = column 25, `r` = column 4 = `(1,1,0)`, `q` = column 11 = `(2,2,1)`, `Lc = [5]`. Here `V = 1`, `0` is a path level of `r` (the frame `(0, 4)` rewrites), `B = Ω_{ψ_1(Ω_{ω+1})}` and `s′ = ψ_0(B + Ω_ω)`. Column 17 = `(5,1,0)` is a copy of `r` under the bump child 12 of `q`, and its first counted child (column 18) has the value of column 5. So the argument of `o(17)` is `B + Ω_ω`, a component of `s′` at the level `0`. It is not `≤ Ω_{s′}`, not `≤ B`, and `V = 1` has only the component `0` at the level `0` (`CexV.not_t2VRAQNDom`). The step context `StepCtx3` is not proved for this matrix in Lean; the measured fields of the invariant hold at it and at all its prefixes (`../../t2-seed-frames/qn-dom-f/cex_check.py`, `cex_inv.py`).
- **Consequence for the whole tree** (`V3AQNCex.lean`, axioms `propext`, `Classical.choice`, `Quot.sound`). `Cex.N` is the prefix of length 33 of the expansion `M[2]` of the matrix above. It is standard (`Cex.standard`: 152 expansions from SRO), and its valuation violates the field `VSmallRAll` of `Inv3V3` at the frame `(4, 11)` at the path level `0` (`Cex.not_vsmallRAll`). Hence no valuation of `N` has `Inv3V3` (`Cex.not_inv3V3`), and **the 17 order residuals of `translation_order_res30` are jointly inconsistent** (`Cex.res30_hyps_false`): with them every standard matrix would have `Inv3V3` (`inv3V3_res30`). The fields of `Inv3V3` have to be changed before the residuals can be closed. By measurement (`cex_inv.py`, with the exact `FrameDom` of `tools/fdom_exact.py`) the field `FrameClosed` fails at the same frame of `N` too.
- How it was found: `../../t2-seed-frames/qn-dom-f/graft3.py`. A `t = 1` expansion whose bad root lies above `r` puts an ascended copy of `r` with its children inside a bump child of `q`; then the column `bump(q)` is appended. From 124 bases of four sets: 4,793 standard matrices, 3,692 of them in the configuration qn (all with `Lc ≠ []`); the statement fails at 1,758 of them (`graft3_ext1x_deep2_e3exp_expP_cap200.log`; the matrices are in `graft3_matrices.txt`). All 4,793 matrices satisfy `VSmallRAll` and `FrameClosed` themselves; of their expansions `M[2]`, 1,758 violate `VSmallRAll` and 2,286 violate `FrameClosed` (`graft3_inv_fields.log`): the same numbers as the failures of `T2VRAQNDom` and `T2SeedQNDomF`. The shortest standard matrix found that violates the two fields has 30 columns (`graft_min_cap200_top120.log`). The 86 sets contain no such matrix: on them the statement has 0 failures (`qn6_*.log`: 236,479 frames with `Lc = []` and 7,686 with `Lc ≠ []` on the 79 sets below 100 MB; 391,148 and 4,068 on expPt2).
- What is proved (`V3AQNPath.lean`), and the method. `v_M(q) = V + ω^(S+1)` where `s′ = V + ω^S` (`qn_vq_eq`); `o_M(q) = Ω_{v(q)}`, `o_M(r) = ψ_V(B + Ω_{v(q)})`. An ancestor of the last column is the last counted child of its parent (`cl_last_of_anc`), and a rewriting frame passes an argument with high summands on unchanged (`frame_up`). So every level `u` of `r` is `v(k)` for a column `k` with `o(k) = ψ_u(B + Ω_{v(q)})` (`path_arg`), and the standard form of `o(k)` gives: every component of `v_M(q)` at `u` is `< B + Ω_{v(q)}` (`qn_levels_lt`). A component of `s′` is a component of `V` or of `ω^S`, and the components of `ω^S` are components of `ω^(S+1)` up to `+1` (`comps_omega_succ`). Below `B + Ω_{v(q)}` a component of `ω^S` is `≤ B`, or `≤ Ω_{s′}` when `B = 0`, or of the form `B + g′` with `B ≠ 0`, `g′ ≠ 0` (`qn_cases`).
- The term lemmas (`V3AQNTerm.lean`): `ω^X = ψ_s(A)` and `ω^(X+1) = ψ_s(A+1)` (`omega_succ_form`); every term of `[V + ω^X, V + ω^(X+1))` contains the summand `ω^X` (`size_between_add`), so a term smaller in size than `ω^X` is not in this interval; hence `g ≤ Ω_{V+ω^(X+1)}` gives `g ≤ Ω_{V+ω^X}` for a component `g` of `ω^X` (`le_Om_of_size`).
- With `Lc = []`, `B = 0` and nothing remains: `t2VRAQNDom_nil`. With `Lc ≠ []` exactly the components `B + g′` remain (`t2VRAQNDom_of_corner`, `QNCornerV`); they are the failure above. Two parts of this remainder are proved impossible (`V3AQNCorner.lean`): at the level `V` (`qn_no_corner_V`, from `VSmallF` of `M`), and when a summand of `B` is at the level `v(q)` (`qn_corner_levels`). At a proper path level with every summand of `B` above `v(q)` the component exists: the remaining residuals `QNCornerV2`, `QNNoCorner` fail at `CexV.M` (measured, `graft3.py`).
- The weak form (`V3AQNWeak.lean`): the size argument lowers `B + Ω_{v(q)}` to `B + Ω_{s′}` (`lt_app_Om_of_size`), so `T2VRAQNDomW` holds for every `Lc` (`t2VRAQNDomW_holds`); it follows from `T2VRAQNDom` (`t2VRAQNDomW_of`). Measured as a check of the evaluator against Lean: 0 failures on the 3,692 grafted matrices. Whether the users of `VSmallRAll` can work with a bound of this shape (`g ≤ pre + Ω_s`) is not examined.
- Fields of the statement and their users. One field. Users: `t2VRASeed_of` (`V3T2VRASeed.lean`), for `VSmallRAll` of `N = M[n]` at the frame `(r, Lc, q)` (through `vra_lift`); and `t2SeedQNDom_ofF` (`V3QNDomF.lean`), which takes the level `u = V` for the second field of `T2SeedQNDom`. In `N` the frame `(r, Lc, q)` rewrites, so the whole statement is used, and the failure of the statement is a failure of `VSmallRAll N`.
- Other false forms.
  - The target without `g ≤ B` (at the levels of `r`, a component of `s′` outside the components of `V` is `≤ Ω_{s′}`): false already on the sets, 6 failures on the 79 sets below 100 MB (`qn6_small_sets.log`, counter `S1`). The smallest (20 columns): `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,1,0)(2,1,1)(2,1,1)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,1,0)(2,1,1)(2,1,1)`, `r` = column 0, `q` = column 12, `V = 0`, `u = 0`, `g = Ω_{Ω_1} + 1`, `s′ = ψ_0(Ω_{Ω_1} + 1)`, `B = Ω_{Ω_{ψ_0(Ω_{Ω_1}+2)}}`.
  - `VSmallRU` (`V3AQNUntrig.lean`): the bound of `VSmallRAll` at every frame without the trigger premise. `T2VRAQNDom` is its instance at the frame `(r, Lc, q)` of `M` up to the term lemmas (`t2VRAQNDom_of_vqDom`). 0 failures on capped samples of the sets (`qn7.py`), false at `CexV.M` (`cex_check.py`).
- Routes that do not give the bound on `B + g′`: the fields of `Inv3V3 M` at the rewriting frames of the path bound the components of `v(k)` and of the state before `k`, not those of the argument; `VSmallRAll` and `FrameClosed` of `M` at `(r, Lc, q)` say nothing because the frame does not rewrite; in every prefix of `M` the child `q` has argument `0` too. These are not gaps of the proof: the bound is false.
- Working files: `../../t2-seed-frames/qn-dom-f` (probes `qn1.py` … `qn7.py`, `graft3.py`, `cex_check.py`, `cex_inv.py`, `cex_weak.py`, `gen_cex.py`, `gen_cex2.py`, and the logs).
