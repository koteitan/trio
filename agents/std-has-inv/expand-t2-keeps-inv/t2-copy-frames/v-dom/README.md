[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# v-dom

at each rewriting copy frame, the components of `V′` that occur in `f(s)` are dominated (`VDomN`)

Status: 🚨 open

## Lemma

At a copy frame `(a, Lv, cv)` and a level `u ≤ V` (as supplied by `T2VRAK`), with `f = shf V V′` and `B = spArg(a, 0, ΣLv)` (the state before the child): if `cv = ψ_s(y)`, `V < s`, the frame rewrites after the shift (`σB < σy` and `Ω_{f(a)} < ψ_{f(s)}(σy)`) and the high part of `σy` is not `0`, then every component `g` of `V′` at `u` that is also a component of `f(s)` at `u` satisfies

`g ≤ Ω_{f(s)}`, or `g ≤ σB`, or (`u ≠ f(a)` and `g ≤ σB + Ω_{f(s)}`), or `g ≤ d` for a component `d` of `f(a)` at `u`.

Here `V = v_P(r)`, `V′ = v_N(r + L)`, `a = v_P(i)`, `P = M[n − 1]`, `N = M[n]`, `f(x) = V′ + σ(x − V)`, `σ = sh V V′`.

Lean: `VDomN`, `vDomN_of_vDomU`, `t2VRAK_vDomN_of_vDomU`, `KVRA3 = VDomN ∧ KAG2`, `qVRAshK_KVRA3` (`V3T2VRAK3.lean`). In the top theorems: `T2AtV3 (fun M _ => T2VRAK VDomN M)` (the hypothesis `hVD`).

## Tree

No children. This lemma is a leaf.

## Points

- **Restated on 2026-11-17.** The old statement `VDomU` (`g ≤ Ω_{f(a)}`, `g ≤ σB` or below a component of `f(a)`, for every component of `V′` at every copy frame) is false on the grafted family: 476 failing components among 2,645,323 (`../../../probe_vdu_graft.py`, `vdu_graft.log`, `vdu_graft2.log` in `agents/std-has-inv`). All 476 are at copy frames that do not rewrite (`V < s` fails, so the child is not moved by the copy); its only user never reads them there.
- `VDomN` is exactly what the only user reads. `qVRAshK_KVRA3` (`V3T2VRAK3.lean`) moves `QVRAt` of a frame of `P` to the copied frame of `N`. It reads the bound only in the branch `V < s` (the other branch is a contradiction), after it has the trigger and the high part of the shifted child, and only for the components of `f(s) = V′ + σ(s − V)` that come from `V′` (the prefix of `V′` kept by `add`, and the summands of `V′` met inside `σ(s − V)`, `comps_sh_levA`). Its conclusion is the repaired `QVRAt` at `f(s)`, so the first alternative is `Ω_{f(s)}` and the weak alternative `σB + Ω_{f(s)}` is allowed below the own level. `VDomU` implies `VDomN` (`vDomN_of_vDomU`, because `Ω_{f(a)} ≤ Ω_{f(s)}`).
- Measured on the grafted family (`../../../probe_vdu_need.py`, `vdu_need_graft.log`; 162,926 standard matrices, `n = 2, 3`): 678,685 components at the frames the user reads, all of them components of `f(s)`; 0 failures of `VDomN`.
- Not proved. The reduction below, which was proved for `VDomU`, goes through a false statement: `VDomUR3` (the former child `absorbed-at-base`) implies `VDomU` in Lean (`t2VRAK_VDomU_of_R3`), so it is false at the same grafted matrices. A proof of `VDomN` has to use that the frame rewrites.
- The old statement and its reduction, kept as a record (all about `VDomU`):
  
  - **Proved (`t2VRAK_VDomU_of_R3`, green, axioms `propext`, `Classical.choice`, `Quot.sound`)**: the hypothesis `hVD` of `translation_order_res30`, in its exact type, follows from the residual `VDomUR3` at the copy frames. The steps: `VDomUR` (`t2VRAK_VDomU_of_R`), `VDomUR2` = `VDomUR` split by the shape of `V′` (`t2VRAK_VDomUR_of_2`), `VDomUR3` = `VDomUR2` without the summands below `ε_0` (`t2VRAK_VDomUR2_of_3`). The reduction is a statement about terms (`vDomU_of_R`: standard `V < V′`, standard `a`, `u ≤ V`); the matrix gives only the standard forms and `V < V′` (`t2CopyResV3`).
  - `VDomUR`, `VDomUR2`, `VDomUR3` are `VDomU` asked only for the components of some summands of `V′` (those with `AbsBase`, below). `VDomU` gives them back (`vDomUR_of_vDomU`, `vDomUR2_of_vDomU`, `vDomUR3_of_vDomU`), so nothing stronger than the old statement has to be proved, and the measurements of `VDomU` cover them.
  - One field: `∀ g ∈ comps u V′, …`. One user: `qVRAshK_KVRA3` (`V3T2VRAK3.lean`, `hVpart`), reached through `t2VRAK_KVRA3_of` in `t2_small_of_framesV3U4` (`V3T2SmallV3U3.lean`). The user reads `VDomU` only after it has `cv = ψ_s(y)`, `V < s`, the trigger `B < y`, `Ω_a < ψ_s(y)` and a nonzero high part of `y`. A form of `VDomU` asked only at such frames would suffice; the type of `hVD` asks it at every copy frame. Restricting to those frames does not remove the instances of the residual: summands with `AbsBase` occur at both kinds of frames (815 instances at 20,055 pairs (frame, level) that the user reads, 1,154 at 30,989 that it does not; `probe_trig.py`, `probe_trig_cap.log`, 16 sets, 1,500 matrices each).
  - How the reduction works, for a component `g` of a summand `q` of `V′`:
    - Step (`vdu_step`): if the head of `a − V` has a subscript `s₀ > V`, a bound at `s₀` (`g ≤ Ω_{f(s₀)}`, or `g` below a component of `f(s₀)`) gives the same bound at `a`. `f(s₀)` is the subscript of a summand of `f(a)`, so `Ω_{f(s₀)} ≤ Ω_{f(a)}` and the components of `f(s₀)` are components of `f(a)`. `desc V n a` iterates this step; `a* = desc V (size a) a`.
    - Base (`vdu_base`): `a* − V = 0`, or its head `h = ψ_s(y)` has `s ≤ V`. Then `f(a*) = V′ + (a* − V)`, and `q` is kept in `f(a*)` (its components are components of `f(a*)`), or absorbed (`q < h`).
    - An absorbed `q` is harmless if `s ≤ u` (no component at `u`, or `q = ψ_s(y′)` with `s = u` and `y′ < y`, and the standard form gives `comps u q ≤ y′`), and if `q` is a summand of `s` (its components are components of the subscript `s` of `h`; for `s = V` this is every summand of `V`).
    - The rest is `AbsBase V V′ u a* q`: `q` absorbed at the base, `u < s`, and `q` not a summand of `s`. The residual `VDomUR` asks the three alternatives of `VDomU` (at `a`, not at `a*`) for the components of these `q`.
  - The term lemmas were tested by brute force before Lean (`term_rec.py`): all standard terms of size ≤ 5 (11,523,080 tuples `(V, V′, a, u)`), and 1,568,303 random tuples built from terms of size ≤ 8 (`V′ = V + W`, `a = V + X` in 60% of them). 0 failures of the step and of the reduction (the test used the conclusion at `a*`, which implies the conclusion at `a`). The residual itself is false for terms alone (the form at `a*` fails in 12,252 of the random tuples).
  - The relation from the matrix, measured on 15 sets, 1,500 matrices each (`probe4.py`, `probe4_cap.log`; 9,707 roots): `V = v_M(r)` (also for `n = 2`), and `V′ = add V W` with `W = 1`, or `W = last(v_N(q))` when `r + L` upgrades to `q = P_0(x)`. In Lean, at every copy frame: `V = v_M(r)` (`vP_eq_ctx`, `V3ACpVEdgeOff.lean`) and `V′ = V + 1` or `V′ = qnS M ρ r L q = V + ω^(1 + Σ bump terms of q in M before x)` (`vx_shape_ctx`, `V3ACpVEdgeM.lean`; from `vx_eq`, `vr_N`, `vq_eq_gexp`). `P_1(x) = r` (`par1_x_r`). `VDomUR2` uses them: a summand of `V′` is a summand of `V`, or `1`, or the last summand `W` of `V′` in the upgrade case.
  - Measured structure on the same sample (`probe2.py`, `probe3.py`, `probe5.py`): no component of `V′` needs the second alternative `sh B`. A component above `Ω_{f(a)}` always lies in a summand of `V′` that is kept in `f(a)`. Every absorbed summand at the base with a nonzero component is of one of the harmless kinds: 1,246 through the subscript `V` (`s = V`), 38 with `s ≤ u`. In that sample no summand with `AbsBase` has a nonzero component; such instances exist elsewhere (the former child `absorbed-at-base`, at the end of this list).
  - Measured at the copy frames (`measure_res.py`, `n = 2, 3`, random samples with seed 11): 0 failures of `VDomU`, of `VDomUR`, and of the stronger form of `VDomUR` with the conclusion at `a*`.
    - 30 sets `graftM36` … `graftC`, at most 6,000 matrices each, the whole set if it has at most 13,000 (`measure_res_small.log`, version 1 of the script, which measures `VDomU` and the stronger form; stopped after these sets): 66,407 `t = 2` matrices, 435,973 pairs (frame, level).
    - The other 49 sets except the big ones, 2,500 matrices each (`measure_res_rest.log`): 27,507 matrices, 161,106 pairs.
    - The five big sets `std_b`, `expPt2`, `ext2n2`, `ext2`, `t2ext`, 40,000 matrices each (`measure_res_big2.log`): 68,970 matrices, 450,646 pairs. `graftA3` and `graftQ3` have no `t = 2` matrix.
    - Earlier measurements of `VDomU`: `tmp/claude/vdu_20261106.log` (273,009 cases on the five sets where `VDomF` fails), and `VDomF` at all levels on the other sets (`tmp/claude/t2vrak86_20261106.log`).
  - Earlier routes, already in Lean, that do not work: the one-step row-1 form `VAncStep` of every `M[n]` and `HVAncStd` are false on grafted standard matrices (`V3VAnc.lean`, `V3VAncStd.lean`, `Ytosk/desc.md` "T2VAncStep は偽"); `VDomF` at all levels fails 9 times on `graftE`; the statement about terms alone is false even when `V` is an initial part of `V′` (`vDomU_false`, term size 8–9, `tmp/claude/vdomu_term.py`).
  - Probes of this directory: `common.py` (frames exactly as `T2VRAK` quantifies them), `probe1.py`–`probe6.py`, `probe_trig.py`, `measure_res.py` (the targets and the first forms of the residuals in one pass), `measure_r3.py` (the instances of `VDomUR3`), `term_rec.py`, `one.py`, `show_ante.py`, `dump.py`.
  - The former child `absorbed-at-base` (`VDomUR3`, `V3ACpVSmall.lean`): `VDomU` for the components of the summands `≥ ε_0` of `V′` that are absorbed at the base of the descent; 24 and 51 instances on the sets, 0 failures there. Its directory was removed on 2026-11-17, when `hVD` was restated; its README is in the git history.
