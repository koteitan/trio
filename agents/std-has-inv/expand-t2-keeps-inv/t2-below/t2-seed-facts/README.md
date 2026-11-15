[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t2-seed-facts

at the seed `r` of every `M[n]`: the relation `SeedRelN` between the arguments of `o_M(r)` and `o_N(r)` (in the case sv the base and the shift of a fundamental sequence, `SVFs2`); in the case C also the decrease of the counted children of `r` (`T2BelowSeedAtI`)

Status: 🚨 open

## Lemma

At a step of type `t = 2` (`r = P_2(x)`, `V = v_M(r)`), in three parts by the case of the seed.

Outside the case sv: for `n ≥ 2` (with `Good3` of `M[m]` for `1 ≤ m < n`), every valuation `σ` of `N = M[n]` whose values at the columns `≥ x` are in standard form and with `v_N(r) = V` (this is given; it is proved by `vr_N`):

- `SeedRelN ρ σ r`: there are `X`, `X′` with `o_M(r) = ψ_V(X)`, `o_N(r) = ψ_V(X′)` and
  - `X′ < X`, and `X′` is in standard form,
  - every summand of `X′` is at least `Ω_{V+1}`,
  - `REr X X′`: `X = P + ψ_a(b)` and `X′ = P + T′` with `T′ ≠ 0`,
  - `RelR V X′ X`: for every level `u ≤ V`, every `c` with `X′ < c ≤ X` and every `g ∈ comps u X′`: `g < X′`, or `g ≤ d` for some `d` in `{0} ∪ comps u c ∪ comps u V`;
- in the case C (`q = P_0(x) ≠ r` and `q` is not the last counted child of `r` in `M`): the values of the counted children of `r` in `N` do not increase from left to right.

In the case sv (`q = r` and `x − 1` upgrades to `x`), about `M` and `T = M.take x` only (`SVFs2 M ρ r L`): with `o_M(r) = ψ_V(X)`, `X₁` the argument of `o_T(r)`, `σ = sh V (V+1)` and `fs X j` the `j`-th member of the fundamental sequence of `X`, there is a natural number `m` with

- base: `X₁ = fs X m`,
- shift: `σ(fs X j) = fs X (j+1)` for every `j ≥ m`,
- side: for every `j > m`, the index `j` is in range (`ValidLt X j`) and `fs X j` is not `X` without its last summand.

Lean: `SVFs2`, `svFs_of_2`, `T2BelowSeedAtI`, `t2Below_of_seedI_absW` (`V3ABlwFs2.lean`); `SVFs`, `core_of_fs`, `svCore_of_fs` (`V3ABlwFs.lean`); `seedRelN_of_fs` (`V3ABlwFsN.lean`); `SeedRelN`, `SVCore`, `hiAt_of_rer`, `svClosed_of_core` (`V3ABlwCore.lean`); `SeedRel`, `seedFactsD_of_rel` (`V3ABlwRel.lean`); `SVClosed`, `seedRel_sv` (`V3ABlwSV.lean`); the earlier forms `T2BelowSeedAtH` (`V3ABlwFs.lean`), `T2BelowSeedAtG` (`V3ABlwCore.lean`), `T2BelowSeedAtF` (`V3ABlwSV.lean`), `T2BelowSeedAtE` (`V3ABlwRel.lean`), `T2BelowSeedAt` (`V3ABlwSplit.lean`), `T2BelowSeedAtC` (`V3ABlwDec.lean`), `T2BelowSeedAtD`, `RwAbove` (`V3ABlwRw.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- The case sv in two parts (proved, `svFs_of_2`): by induction on `k`, base and shift give `σ^k(X₁) = fs X (m+k)`, which is the equation `SVFs` below. The shift is a statement about the term `X` and `V` only. Measured (`../probe_svfs2.py`, `../svfs2_small_cap20000.log`; the 79 sets, 20000 matrices sampled from each): 20,826 steps of the case sv; the base holds in all; the shift and the side condition hold in all 124,956 instances (`j = m, …, m+5`); `m = 1` in 19,854 steps, `2` in 670, `3` in 246, `4` in 54, `5` in 2. The 7 larger sets, 100,000 sampled from each (`../svfs2_big_cap100000.log`): 5,948 steps, the base holds in all, the shift and the side condition in all 35,688 instances. In all measured steps `v_M(x − 1) = V + ω`, `v_T(x − 1)` is the `m`-th member of the fundamental sequence of `V + ω` (`v_T(x − 1) = V + 1`), so `m` is the index at which the subscript of `o(x − 1)` sits in `X₁`.
- The equation `SVFs` (`σ^k(X₁) = fs X j` for some natural `j` in range, and `σ^k(X₁)` is not `X` without its last summand), and what it gives (proved, `svCore_of_fs`, `core_of_fs`): a member `fs X j` of the fundamental sequence at a natural index is below `X` (`fs_lt`), satisfies `fs X j ◁ X` (`lhd_fs`, `lhd_natT_z`), hence `RelR V (fs X j) X`, and differs from `X` only at the right end because `fs` acts on the last summand (`fs_app`). So `SVFs` gives `SVCore` (`X_k < X`, `REr X X_k`, `RelR V X_k X`), which gives `SVClosed` and `SeedRel` at every valuation of every `M[n]`. Example: `M = (0,0,0)(1,1,1)(2,1,0)(1,1,1)`, `V = 0`, `X = ψ_ω(Ω_ω)`, `X₁ = ψ_ω(Ω_1)`, `X_k = ψ_ω(Ω_{k+1}) = fs X (k+1)`.
- Measurement of `SVFs` (`../probe_svfs.py`, `../svfs_small_cap20000.log`; the 79 sets, 20000 matrices sampled from each): 20,826 steps of the case sv, `k = 1, …, 4`, 83,304 instances, 0 failures; and the 7 larger sets, 100,000 sampled from each (`../svfs_big_cap100000.log`): 5,948 steps, 23,792 instances, 0 failures. The cofinality class of `X` is `ω` in all of them (so `ValidLt` holds for every index). On the 79 sets the least index is `j = k + 1` in 79,416 instances and `k + 2, …, k + 5` in the others.
- The same condition for the argument `X′` of `o_N(r)` in the other cases (`../probe_fsarg.py`, `../fsarg_small_cap6000.log`; the 79 sets, 6000 sampled from each, `n = 2, 3`): `X′ = fs X j` for some natural `j` holds in all 9,964 instances of C1 (and all 18,372 of sv), in 59,336 of 113,882 of qr (exactly the instances with `X′ ◁ X`), in 23,894 of 63,020 of qn, and in none of the 2,038 of C2. Where it holds, `SeedRelN` follows from it together with the standard form and the high summands of `X′` (`seedRelN_of_fs`). It is not a form of the lemma for qr, qn, C2.
- False form: the same equation with `fsD` and the index condition `DV` (`fsD_lt`, `lhd_fsD`). `DV X j` is false whenever the cofinality class of `X` is `ω`, which is the case in every measured instance of sv.
- `SeedRel` is `SeedRelN` together with "every summand of `X` is at least `Ω_{V+1}`"; this field follows from `X′ < X`, the high summands of `X′` and `REr` (`hiAt_of_rer`, `seedRel_of_N`). `SVClosed` is `SVCore` together with the standard form and the high summands of the iterates; these are proved (`svClosed_of_core`: `isOT_shIt`, and `T2SeedSVFix.hi` with `allGe_sh`).
- What `SeedRel` gives (proved, `seedFactsD_of_rel`): `RClaimU U ρ σ r` for every `U`, `REr`, `o_N(r) ◁ o_M(r)`, and the standard form of `o_N(r)`. `H V X = X` and `H V X′ = X′` because the summands are high (`H_of_high`); `RelR` gives `RelRU`, where a component dominated by a component `d` of `V` is handled by the premise of `RClaimU`; `RelR V X′ X` gives `PRelA V X′ X`, hence `◁` (`lhdE_psi_of_prelA`); the standard form is Buchholz's Lemma 3.4 (`closed_of_relR`).
- The case sv in closed form, the step before the equation (proved, `seedRel_sv`): `o_N(r) = ψ_V(σ^{n−1}(X₁))` by `seed_r_value_svV3`, whose input `SVRel` is proved in the step context (`sv_rw_ofV3`, `t2SVStrict_holds`) and whose other input, the decrease of the counted children of `r` in `N`, is `seed_dec_notC`. So `SVClosed` gives `SeedRel` at every valuation of every `M[n]`. Measured directly (`../probe_sv.py`, `../sv_small_cap20000.log`; the 79 sets, 20000 matrices sampled from each): 20,826 steps of the case sv, `k = 1, …, 4`, 83,304 instances, 0 failures in every field; the closed form agrees with the evaluator in all 41,652 checks (`k = 1, 2`).
- Weaker forms are also proved to suffice, in case `SVFs2`, `SVFs` or `SeedRel` turns out to be too strong somewhere: `T2BelowSeedAtH` (`SVFs` in the case sv), `T2BelowSeedAtG` (`SVCore` in the case sv), `T2BelowSeedAtF` and `T2BelowSeedAtE` (`SeedRel` with all its fields; in `T2BelowSeedAtE` in every case, without the closed form), `T2BelowSeedAtC` (the four fields of `t2-below` as they are, the decrease only in the case C), and `T2BelowSeedAtD` (in addition `RClaimU` only if `RwAbove M ρ r`: `r` is the last counted child of some `k` and the frame of `k` at `r` rewrites in `M`; otherwise `r` has no path level and `RClaimU` is vacuous, `rclaimU_vacuous`).
- Measurement of `SeedRel`, field by field (`../probe_rel.py`; `relR` is decided exactly with `tools/lhd_exact.py`; `n = 2, 3` unless stated):
  - all matrices of the 79 sets below 100 MB (5,142,121 matrices; `../rel_full_part0.log`, `../rel_full_A.log`, `../rel_full_B.log`): 2,116,124 instances, 0 failures in every field;
  - the 7 larger sets, 100,000 matrices sampled from each (`../rel_big_cap100000.log`): 344,746 instances, 0 failures in every field (an earlier sample of 20000 from each, `../rel_big_cap20000.log`: 68,942 instances, 0 failures). These sets were not measured in full;
  - `n = 4, 5`, 1500 matrices sampled from each of the 79 sets (`../rel_small_n45_cap1500.log`): 62,922 instances, 0 failures in every field.
  - In the sampled runs (6000 matrices from each of the 79 sets and 20000 from each of the 7; 276,218 instances) every component of `X′` at the levels `≤ V` is below `X′` in 262,078 instances (so `RelR` holds by its first alternative); 14,140 need the domination by the components of `c` or of `V`.
  - The decrease in the case C: 12,002 + 1,870 instances in the sampled runs, 0 failures (`../probe_fields.py`).
- Measured structure, by case (`../probe_fields.py`, `../probe_seed.py`; the 79 sets, 103,638 steps, 207,276 instances):
  - in every instance `X = P + t` and `X′ = P + t′` with single summands `t′ < t`. The subscript of `t′` is below the subscript of `t` in all instances of qr and qn, and in most of sv, C1, C2; it is equal in 4,356 of 18,372 (sv), 560 of 9,964 (C1), 62 of 2,038 (C2);
  - qr: `CL_N(r) = CL_M(r)`, the earlier children keep their `o`, `o_N(x) < o_M(x)`. `X′ ◁ X` at all levels holds in 59,336 instances and fails in 54,546 (smallest: `(0,0,0)(1,1,1)(1,1,1)`, `n = 2`); `RelR V X′ X` holds in all;
  - qn: `CL_N(r) = CL_M(r)`, the earlier children keep their `o`, `o_N(q) < o_M(q)` and never `o_N(q) ◁ o_M(q)` (the subscript of `o(q)` changes: `v_N(q) = V + ω^E`, `v_M(q) = V + ω^{E+1}`); the frame of `r` at `q` does not rewrite in `M` and rewrites in `N`, always;
  - sv: `CL_N(r) = CL_M(r) ++ [x]`; C1, C2: `CL_N(r) = CL_M(r) ++ [q]`. In these three cases some earlier child of `r` has different `o` in `N` and in `M` (in sv and C1 they are the values of `M.take x`: `data_sv`, `data_C`);
  - `RwAbove M ρ r` holds in 50,014 of the 103,638 steps.
- False form: "`X = P + t`, `X′ = P + t′`, and every component of `t′` at a level `u ≤ V` is at most `X′` or at most a component of `P` or of `V` at the level `u`" (`../probe_tail.py`, field `dom`; the 79 sets, `../tail_small_cap6000.log`). It fails in 102 of 63,020 instances of the case qn and in 118 of 9,964 of the case C1; it holds in all instances of qr, sv, C2. There the domination needs the components of the terms `c` between `X′` and `X`. Smallest counterexample found: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,0,0)(5,1,1)(6,1,1)(7,1,0)(5,1,0)(6,2,0)(3,2,1)`, `n = 2`, level `u = 0`.
- The decrease of the counted children of `r` outside the case C is proved (`seed_dec_notC`, see `../README.md`). In the case C1 it would follow from `data_C` and `CRel.decP` (the last counted child of `r` in `M.take x` has a subscript above `v_N(q)`); `CRel.decP` comes from the open lemmas `HSibColV3` and `SeedVFResV3R21`. Not done. The case C2 has no such lemma yet.
- The known route to the core (`X′ < X`, `REr`, `RelR`) is by closed forms. Here it was carried out for the case sv, down to `SVFs2`; the three parts of `SVFs2` were not attempted, and the other cases were not tried. What exists, read in the Lean sources:
  - `seed_r_value_qrV3`, `seed_r_value_qnV3`, `seed_r_value_svV3`, `seed_r_value_CV3` (`V3SeedPF.lean`) give `o_N(r)` in closed form (iterates of the shift `sh V V′`) from the bundles `QRRel`, `QNRel`, `SVRel`, `CRel`;
  - `SVRel` is proved in the step context (`sv_rw_ofV3`, `t2SVStrict_holds`). `QRRel.w1` comes from `QRNoSwitchD` (lemma `qr-no-switch`); `QNRel.σB` and `CRel.decP` come from `HSibColV3` (lemma `sibling-v-le`). So this route is free of other open lemmas only in the case sv. The chain `seedPFResV3R18_of` … `seedPFResV3_of` that produces these bundles does not use `t2-below`; the chain of `SeedVFResV3R*` does (`seedVFResV3R8_of`), so it cannot be used here;
  - in the old context the `◁` at the seed was derived from closed-form residuals that were never proved: `T2SeedQRRes.vs`, `T2SeedQRRes.dom` (`seqZ_lhd`), `T2SeedQNRes.base` for `k ≥ 1`, `T2SeedSVRes.lhd`, `T2SeedCRes.lhd` (`seedL_qr`, `seedL_qn`, `seedL_sv`, `seedL_C`), and the standard form from `T2SeedQROT`, `T2SeedQNOT`, `T2SeedSVOT`, `T2SeedCOT`;
  - the case C2 has no closed form; the open lemmas `c2-kids` and `c2-root-rel` describe the children and the argument of `r` there.
