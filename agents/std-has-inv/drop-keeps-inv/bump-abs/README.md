[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# bump-abs

at a bump term that changes, above `ε_0` and outside the lost leaf bump child, the summands of `v(P_1 i)` are absorbed by `◁`, or the weak route holds (`HBumpAbs`)

Status: 🚨 open

## Lemma

Let `M` be standard (`≠ SRO`, length `≥ 2`) with `Inv3V3 M ρ rk`, and `x` its last column. Then `BumpAbsR M x ρ` holds: for every valuation `σ′` of `M.take x` (`Cons`) and every column `i` with rows 1 and 2 nonzero such that

- no bump child of `i` has `x` as its only child, unless `v(x) = 0`,
- the drop takes the strong route at `i` (`StrongG M x ρ i`), or the parent of `x` is not a bump child, or `v(x) = 0`,
- it is not the case that `x` is a bump child of `i` and every bump term of `i` in `M.take x` (at `σ′`) equals the one in `M`, and
- the bump term `W` of `i` in `M` is not below `ε_0`,

one of the following holds. Write `W = bumpW M ρ i` for the bump term of `i` in `M` and `W′ = bumpW (M.take x) σ′ i` for the bump term in `M.take x`.

- Strong: every summand `r` of `v(P_1 i)` with `r < W` and not `r < W′` satisfies `r ◁ W`.
- Weak route: `WkVA (σ′.v i) (ρ.v i)` (`1 ≤ σ′.v i < ρ.v i`, standard), `WCSP2 M ρ i (σ′.v i)` and `CntX M ρ i`.

`bumpAbsCB2_of_R` gives the input `ab` (`BumpAbsCB2`, the same statement without the last two conditions) from this.

Lean: `HBumpAbs`, `BumpAbsR`, `bumpAbsCB2_of_R`, `bumpAbs_lost` (`V3ADrDrop.lean`), `BumpAbsCB2` (`WfSdH4.lean`), `StrongG`, `XParNB`, `bumpW` (`V3BumpDrop.lean`), `CntX` (`V3DropMain.lean`), `WCSP2` (`WfDrE1.lean`), `lhd_omega_succ`, `single_between` (`V3T2Q.lean`), `lhd_lt_small` (`V3DropAsm.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- On the grafted family (2026-11-17; `../probe_ab.py` through `agents/std-has-inv/probe_others_graft.py`, `dropleaves_graft.log`): 8,421 instances, 2,082 by the weak route (`v′(i)` not `⊴ v(i)`, `x` below or a child of a bump child), the rest strong. The probe classifies and has no failure counter; the input `ab` of the drop lemma, which this lemma gives, has 0 failures there (`drop_inputs_graft.log`).
- Where it is used: once, in `bump_relBI` (the copy of `bump_relB2` of `WfSdP2.lean`), in the strong case of the `v` step at a bump-type column `i < x` whose `v` changes, when the bump term is not below `ε_0`. It is called with `σ′ = ρ′` and with the guard `StrongG`. Below `ε_0` the absorption is automatic (`lhd_lt_small`).
- Proved: the case `W < ε_0`, where every smaller standard term is `◁ W` (`lhd_lt_small`).
- Proved (`bumpAbs_lost`): the case where `x` is a bump child of `i` and the earlier bump terms of `i` do not change. `x` has no children, so its bump term is `1`; the bump term of `i` is `W = ω^(S+1)` in `M` and `W′ = ω^S` in `M.take x`. A summand `r` with `ω^S ≤ r < ω^(S+1)` is `ω^S` (`single_between`), and `ω^S ◁ ω^(S+1)` (`lhd_omega_succ`).
- The statement is wider than its use: it quantifies over every `σ′` and every `i` (also `i ≥ x`, where `σ′` is arbitrary), and it has the guards "the parent of `x` is not a bump child" and `v(x) = 0`, which the present drop lemma does not use. For the induction a form with `σ′ = ρ′`, `i < x`, `ChgX M x false i` and `StrongG` suffices. It cannot replace the residual: the field `ab` of `DropInputsV3` has to be produced in full (other files use the fields directly, for example `V3AT0S2W.lean`), and the drop conclusion does not give the absorption when `v′(i) ⊴ v(i)`.
- An instance needs `W′ ≠ W`: a summand `r` with `r < W` and not `r < W′`.
- Measured in the original form (`probe_inputs.py`; random samples of at most 3,000 matrices of each of the 79 sets below 100 MB, 195,821 matrices; 0 failures): 3,796,711 pairs `(M, i)` pass the guards; 5,085 of them have a summand `r` as above. Strong: 4,292. Weak route: 793. By the type of `x`: `t = 2` 2,718, `t = 1` 2,347, `t = 0` 20. No instance at `i = x`.
- Classes of the instances with `i < x` (`probe_ab.py`; the same samples; log `log_ab_cap3000.txt`): see the numbers at the end of this list.
- False forms found earlier (comments in `V3BumpDrop.lean`, `WfSdH4.lean`): the absorption for every summand `r ≥ ω^2` below `W` (`BumpAbsS`, false on T0Ext: `r = ω^2` is absorbed by `W′ = Ω_1`); the form without the guards (the collapse at `x` reaches `v(i)` weakly through upgrades); the weak route with `WCSP` in place of `WCSP2` (false on graftE).
- Earlier probe: `tmp/wf/WfSdH/abcb2.py`.
- Numbers (79 sets; instances with `i < x`: 5,085). `x` is a bump child of `i` and the earlier bump terms do not change in 2,191 (the proved case; all strong). Outside this case there are 2,894 instances: strong 2,101, weak route 793; `x` lies below a bump child of `i` in 2,880, is a child of a bump child in 9, is a bump child with a changed earlier bump term in 5, other positions 0. The guard `StrongG` fails in 0 instances.
- Numbers for `ε_0` (`probe_small.py`; 79 sets; log `log_small_cap1000.txt`). Outside the lost leaf bump child, `W < ε_0` in 1 instances (proved). The residual `BumpAbsR` has 991 instances: strong 696, weak route 295.
