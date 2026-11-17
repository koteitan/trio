[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# upg-abs

at the lost upgrade of `x − 1`, above `ε_0`, the summands of `v(P_1(x − 1))` are absorbed by `◁`, or the weak condition holds (`HUpgAbsC`)

Status: 🚨 open

## Lemma

Let `M` be standard (`≠ SRO`, length `≥ 2`) with `Inv3V3 M ρ rk`, and `x` its last column. Assume `x − 1` upgrades to `k`. Write `V = v(P_1(x − 1))` and `W = bumpW M ρ k`, the bump term of `k`; then `v(x − 1) = v(k) = V + W`. Assume that neither `W` nor `V` is below `ε_0`, and that `V` is not a prefix (as a list of summands) of `v(P_0(x − 1))`. One of the following holds (`UpgAbsE M ρ`).

- Strong: every summand `q` of `V` with `q < W` satisfies `q ◁ W`.
- Weak: `WCSP2 M ρ (x − 1) (V + 1)`, that is, `CS (V + 1)` (every component of `V + 1` at the level `0` is below `Ω_1`) or `WCS2 (v(P_0(x − 1))) (V + 1)` (at every level `u ≤ v(P_0(x − 1))`, a component of `V + 1` is at most `Ω_{V+1}` or at most a component of `v(P_0(x − 1))`).

`upgAbsC_of_E` and `ua_of_upgAbsC` give the input `ua` of `DropInputsV3` (which is stated for every `W` with `v(k) = V + W`, `W ≠ 0`, and without these premises) from this.

Lean: `HUpgAbsC`, `UpgAbsE`, `upgAbsC_of_E`, `UpgAbsC`, `ua_of_upgAbsC`, `cs_of_lt_E0`, `add_one_lt_E0`, `wcs2_of_prefix`, `UpgSide`, `UpgSide.toC` (`V3ADrDrop.lean`), `WCSP2`, `WCS2` (`WfDrE1.lean`), `upg_target_val` (`V3GroupA.lean`), `add_right_injective` (`V3T2UpgAbs.lean`), `lhd_lt_small` (`V3DropAsm.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- On the grafted family (2026-11-17, plan step 3; `../../probe_others_graft.py` with `../probe_ua.py`, `dropleaves_graft.log` in `agents/std-has-inv`): 33,234 instances (7,183 strong, 1,432 by `weakCS`, 24,619 vacuous). **The single form `UpgSide` fails at 59 of them**, all in the class `k = x`, vacuous for the lemma; so `UpgSide` can serve as the route only with the premise that excludes the vacuous case. The lemma itself has no failure there.
- Where it is used: once, in the `v` step of the drop lemma at `i = x − 1` with row 2 zero (`pv_of_hardWI`). In `M.take x` the column `x − 1` is last and has no upgrade, so `v′(x − 1) = V + 1`. The strong alternative gives `V + 1 ⊴ V + W` (`v_frame_xm1`). Otherwise the weak alternative of `PV2` at `x − 1` needs `WCSP2 M ρ (x − 1) (V + 1)`.
- Proved (`V3ADrDrop.lean`):
  - The quantifier over the decompositions is not needed. `W = bumpW M ρ k` is the only `W` with `v(k) = V + W` (`upg_target_val`, `add_right_injective`). Measured as well: 1 decomposition in each of 106,944 instances.
  - If `W < ε_0`, the strong alternative holds: below `ε_0` every smaller standard term is `◁` (`lhd_lt_small`).
  - If `V < ε_0`, the weak alternative holds: `V + 1 < ε_0`, and a standard term below `ε_0` has `CS` (`cs_of_lt_E0`).
  - If `V` is a prefix of `v(P_0(x − 1))`, the weak alternative holds: the components of `V + 1` are components of `V` or `0`, and the components of `V` are components of `v(P_0(x − 1))` (`wcs2_of_prefix`).
- Classes with respect to `ε_0` (`probe_small.py`; random samples of at most 1,000 matrices of each of the 79 sets below 100 MB; log `log_small_cap1000.txt`): see the numbers at the end of this list.
- Classes of the instances with `W` and `V` not below `ε_0` (`probe_uae.py`; at most 3,000 matrices of each of the 79 sets; log `log_uae_cap3000.txt`; 5,817 instances, of 106,944 instances of the original form): `V` is a prefix of `v(P_0(x − 1))` in 3,151 (proved). The residual `UpgAbsE` has the other 2,666 instances: all summands of `V` below `W` are `◁ W` in 1,184, no summand of `V` is below `W` in 72, weak with `CS (V + 1)` in 34, weak with `WCS2` only in 1,376. In 1,090 of the last ones `x − 1` upgrades to its own parent (`k = P_0(x − 1)`).
- Measured classes of the original form (`probe_ua.py`; random samples of at most 3,000 matrices of each of the 79 sets below 100 MB; 106,944 instances, 0 failures; log `log_ua_cap3000.txt`):
  - no summand of `V` is below `W`: 69,616; all such summands are `◁ W`: 4,834; the absorption fails: 32,494.
  - where it fails: `CS (V + 1)` holds in 31,118, only `WCS2` in 1,376.
  - `k = x` in 5,928 instances, `k` an ancestor of `x − 1` in 101,016. `P_0(x − 1) ≠ P_1(x − 1)` in all instances.
- Measured stronger form (`UpgSide`): the weak alternative `WCSP2 M ρ (x − 1) (V + 1)` holds in all 106,944 instances, also where the absorption is strong or vacuous. `UpgSide.toC` gives `UpgAbsC` from it. So the residual can be taken as the single statement "whenever `x − 1` upgrades, `V + 1` has the weak component condition", with no `◁`. It is not measured on the 7 sets above 100 MB.
- What `WCS2 (v(P_0(x − 1))) (V + 1)` says. `P_1(x − 1)` lies on the `P_1` chain of `p = P_0(x − 1)`, so `v(p)` is `V` followed by the last terms of the columns of the chain, with absorption. A summand of `V` that survives in `v(p)` contributes the same components to both sides. So the condition is about the summands of `V` that are absorbed on the chain: their components must be at most `Ω_{V+1}` or at most a component of `v(p)`. In one inspected example (`show_ua.py`) the absorbing term contains `V` as a subscript, which gives the domination. No invariant of `Inv3V3` states this.
- False: the same domination for every `P_1`-ancestor pair (`probe_ancdom.py`; random samples of at most 1,500 matrices of each of the 79 sets below 100 MB; log `log_ancdom_cap1500.txt`). The statement "for every column `p` and every `P_1`-ancestor `m` of `p`, `WCS2 (v(p)) (v(m))`" fails in 656 of 2,078,797 pairs with `m = P_1(p)` and in 41 of 1,242,142 pairs with a higher ancestor; the bound `Ω_{v(m)+1}` in place of `Ω_{v(m)}` does not help. Smallest counterexample: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,1,0)(2,1,0)(3,2,1)(4,2,1)(5,1,0)`, `p = 11`, `m = 10`. So `UpgSide` is not a consequence of a statement about all ancestor pairs; it uses that `x − 1` is the column before the last one and upgrades. In all 56,809 measured instances `P_1(x − 1)` lies on the `P_1` chain of `P_0(x − 1)`.
- The second part of the original input `ws` (`WeakCS2`) at `i = x − 1` is the weak alternative here, under the premise that `V + 1` is not `⊴ v(x − 1)`. The induction does not use `WeakCS2` there (see `bump-weak-src`).
- False form found earlier: the strong alternative alone (`UpgAbsX`).
- Earlier probes: `tmp/wf/WfInvD/invd.py`, `tmp/wf/WfReM/hdropB.py` (an earlier form with one more conjunct).
- Numbers for `ε_0` (79 sets; 38,491 instances of the original form; 0 failures). `W < ε_0` (proved, strong): 19,004. `W` not below `ε_0` and `V < ε_0` (proved, `CS (V + 1)`): 17,542. The other 1,945 instances: no summand of `V` below `W` 1,064, all such summands `◁ W` 391, weak with `CS (V + 1)` 12, weak with `WCS2` only 478 (for the prefix case and the residual `UpgAbsE` see the classes above).
