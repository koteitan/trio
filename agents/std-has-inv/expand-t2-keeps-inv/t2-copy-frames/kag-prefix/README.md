[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# kag-prefix

the components of `s − V` at the moving positions are dominated at each copy frame (`KG2`, from `KG3`); the first field of `KAG2P` is not needed (2026-11-19)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

At a copy frame `(a, Lv, cv)` and a level `u` (as supplied by `T2VRAK`), with `f = shf V V′`:

1. outside the initial-part case (the case where `V`, `V′`, `a`, `u`, `f(a)` are in standard form, `u ≤ V ≤ a`, `V < V′` and `V′ = V + W`): every component `d` of `a` at `u` satisfies `d ≤ Ω_{f(a)}` or `d ≤ d′` for a component `d′` of `f(a)` at `u`,
2. if `cv = ψ_s(y)` and `V < s`: every `g ∈ compsAN V u n (s − V)` satisfies `g ≤ Ω_s`, or `g ≤ spArg(a, 0, ΣLv)`, or `g ≤ d` for some `d ∈ compsAN V u m (a − V)`.

Lean (since 2026-11-19): `KVW`, `qVRAshK_KVW`, `ka_split`, `t2_small_of_framesW`, `hFD_resWG`, `translation_order_res38`, `translation_surj_res48` (`V3TopKA.lean`); `KG3`, `kG2_of_kG3` (`V3ACpVKG.lean`). The former statement: `KAG2P`, `kag2_first_of_prefix`, `kAG2_of_P` (`V3KAG2Prefix.lean`). The reduction: `t2VRAK_KAG2P_of_WC3`, `RootEdgeWC` (`V3ACpVEdgeC.lean`); `t2VRAK_KAG2P_of_WB3`, `RootEdgeWB` (`V3ACpVSmall.lean`); `t2VRAK_KAG2P_of_W3`, `t2VRAK_KAEdge_of_W`, `RootEdgeW` (`V3ACpVEdgeW.lean`); `t2VRAK_KAG2P_of_M3`, `t2VRAK_KAEdgeOff`, `vP_eq_ctx` (`V3ACpVEdgeOff.lean`); `t2VRAK_KAG2P_of_M`, `t2VRAK_KAEdge_of_M`, `vx_shape_ctx`, `RootEdgeM`, `KAEdgeOff` (`V3ACpVEdgeM.lean`); `t2VRAK_KAG2P_of_edge3`, `kG2_of_kG3`, `KG3` (`V3ACpVKG.lean`); `t2VRAK_KAG2P_of_edge`, `ka_of_edge`, `ka_aux`, `KAEdge`, `KG2` (`V3ACpVKA.lean`). Namespace `Ytosk.ACpV`.

## Tree

- ✅ [root-edge](root-edge/README.md) — the statement `RootEdgeWC` is not needed (2026-11-19; see kag-prefix)
- ✅ [root-edge-n2](root-edge-n2/README.md) — at every copy frame `v_P(r) = v_M(r)`, so the root edge at the frames with `v_P(r) ≠ v_M(r)` holds (`KAEdgeOff`)
- 🚨 [moving-comps](moving-comps/README.md) — the components at the moving positions of `s − a` are dominated (`KG3`)

## Points

- **The first field is not needed (2026-11-19, codex task 17; checked here; `V3TopKA.lean`, axioms `propext`, `Classical.choice`, `Quot.sound`).** `KA` was read in one place, case B of the copy transport (a component `g` of `s − V` at a position that does not move, with `g ≤ d` for a component `d` of `a` from `QVRAt` of `P`). There `FDRootW` (the second field of `FDInW`, [fd-inputs](../fd-shift/fd-inputs/README.md)) closes it: if `g ≤ B + Ω_s`, the weak alternative holds; otherwise either a component of `a` above `g` is dominated in `f(a)`, or every component of `V` above `g` is; and `ka_split` (no hypothesis) says that `d` is a component of `V` or is dominated in `f(a)` (`ka_aux` without `KAEdge`). The transport `qVRAshK_KVW` takes `KVW = FDInW ∧ KG2`; `hFD_resWG` needs only `KG2` (as before, `hFD` read only the second field). The top theorems `translation_order_res38`, `translation_surj_res48` take `T2VRAK KG3` ([moving-comps](moving-comps/README.md)) in place of `T2VRAK KAG2P`, so the child `root-edge` is not needed. The statement `KAG2P` and the reduction below are kept as a record.
- **Proved (`t2VRAK_KAG2P_of_WC3`, green, axioms `propext`, `Classical.choice`, `Quot.sound`)**: the hypothesis `hAGP` of `translation_order_res30`, in its exact type, follows from the two residuals `RootEdgeWC` and `KG3` (the open children). `KAEdgeOff` is proved (`t2VRAK_KAEdgeOff`). Intermediate forms: `t2VRAK_KAG2P_of_WB3` (from `RootEdgeWB` and `KG3`), `t2VRAK_KAG2P_of_W3` (from `RootEdgeW` and `KG3`), `t2VRAK_KAG2P_of_M3` (from `RootEdgeM` and `KG3`), `t2VRAK_KAG2P_of_M` (from `RootEdgeM`, `KAEdgeOff`, `KG3`), `t2VRAK_KAG2P_of_edge3` (from `KAEdge` and `KG3` at the copy frames), `t2VRAK_KAG2P_of_edge` (from `KAEdge` and the unchanged second field `KG2`).
- `KAEdge V V′ u` (the root edge): for every summand `q` of `V` that is not a summand of `V′`, every component `g` of `q` at `u` is `≤ Ω_{V′}`; or the last summand of `V′` is `ψ_V(y)`; or `q` is below the last summand of `V′` and `g` is below a component of `V′` at `u`. It follows at every copy frame from `RootEdgeWC` (`rootEdgeWB_of_C`, `rootEdgeW_of_B`, `t2VRAK_KAEdge_of_W`): the cases where the added summand `ψ_w(Y)` has `w = 0`, `w = V`, `w < u` or `u = w`, the lost summands below `ε_0` and the lost summands that are summands of `w` are proved.
- The relation from the matrix, in Lean: at every copy frame `V = v_P(r) = v_M(r)` (`vP_eq_ctx`), and `V′ = v_N(r + L)` is `V + 1` or, for `q = P_0(x) ≠ r`, `qnS M ρ r L q = V + ω^(1 + Σ bump terms of q in M before x)` (`vx_shape_ctx`). Field 1 is derived for every copy frame, also in the initial-part case; `KAEdge` holds trivially there (`kAEdge_of_prefix`).
- Users of the fields: only `qVRAshK_KVRA3` (`V3T2VRAK3.lean`), through `t2VRAK_KAG2_of_P` and `t2VRAK_KVRA3_of`. Field 1 (`hKA`) is read for a component `d` of `a` that bounds a component of `s − V` at a position that does not move. Field 2 (`hKG`) is read for a component of `s − V` at a moving position. Both are read only after `cv = ψ_s(y)`, `V < s`, the trigger and a nonzero high part of `y` are known.
- How field 1 is reduced (`ka_aux`): `a = Q + (a − V)`, and the summands of `Q` are summands of `V` (`sub_split`, standard `V ≤ a`).
  - A component of `a − V` is carried by `σ`, by the induction of `kag_prefix_aux` (its two statements, for `σ t` and for `f(a)`, are proved together).
  - A component of a summand `q` of `Q`: if `q` is a summand of `V′`, it is kept in `f(a) = V′ + (a − V)`, because `q ≥` the head of `a − V` (`mem_summands_add_of_ge`). Otherwise `KAEdge` gives one of three things: `g ≤ Ω_{V′} ≤ Ω_{f(a)}`; or the last summand `W` of `V′` is `ψ_V(y)`, and then `q ≤ V < Ω_V ≤ W`, `W` is kept in `f(a)` and `g` is a component of the subscript `V` of `W`; or `q < W` and `g ≤ d` for a component `d` of `V′`, and then every summand of `V′` is `≥ W > q ≥` the head of `a − V`, so all of `V′` is kept in `f(a)`.
- `KAEdge` speaks of `V = v_P(r)`, `V′ = v_N(r + L)` and `u` only. The column `i`, the frame and `a` are gone.
- How field 2 is reduced (`kG2_of_kG3`): for standard `V ≤ a ≤ s`, `s − V = (a − V) + (s − a)`; a moving component of `a − V` is the third alternative with `d = g`, so only the moving components of `s − a` are left. `KG3` is a restriction of `KG2` (`kG3_of_kG2`).
- Measured on the sample of 15 sets, 1,500 matrices each (`probe_ka.py`, `probe_ka_cap.log`):
  - Field 1: 87,671 components are `≤ Ω_{f(a)}`. Of the 2,052 above `Ω_{f(a)}` every one is literally a component of `f(a)`. Outside the initial-part case all of them (168) come from `a − V`, none from `Q`.
  - Field 2: 3,256 moving components are literally moving components of `a − V`; 7,231 are `≤ Ω_s`; 134 need `≤ spArg(a, 0, ΣLv)`. The third alternative is never needed with `g ≠ d`. Every frame with a moving component outside `a − V` has `P_1(c) = i`, row 2 of `c` equal to 1, and no upgrade at `c` (so `s = v_P(c) = a + ω^(1 + bump terms)`).
- Measured at the copy frames (`../v-dom/measure_res.py`; the three runs listed in `../v-dom/README.md`: 162,884 `t = 2` matrices, 1,047,725 pairs (frame, level), 86 sets): 0 failures of field 1 outside the initial-part case, of the root edge `KAEdge`, and of the shapes `V = v_M(r)`, `V′ = add V (last V′)`. Field 2: `KAG2` was measured with 0 failures on the 86 sets on 2026-11-06 (`tmp/claude/kag2_20261106.log`, `tmp/claude/t2vrak86_20261106.log`).
- The statement about terms alone is false outside the initial-part case (term size 8–9; `tmp/claude/kag2_term.py`, `kag2_prefix.py`).
- Probes of this directory: `probe_ka.py` (both fields), `probe_edge.py`, `probe_edge2.py` (the root edge at the frames); in `root-edge`: `measure_edge_m.py` (on `M` alone), `measure_edge_w.py` (the residual at the levels of the frames), `probe_w.py`. The frames and the loader are in `../v-dom/common.py`.
