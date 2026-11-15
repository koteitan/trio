[← Back](../README.md) | [English](refactor.md) | [Japanese](refactor-ja.md)

# refactor

the edits that remove `HFrameV3` in its present form from the top theorems

This is a plan. It was not carried out and not compiled: it edits existing files. What is verified is named below.

## What is verified

- `draft_deps3.lean` (green; it imports the 844 roots of the committed `lakefile.toml` and `V3AFrMain`) lists every
  declaration of the build that mentions a frame field of `Inv3V3`, its constructor, `FrameV3`, `FrameAtN`,
  `inv3V3_of_parts` or a leaf condition; the output is `deps3.log`. Files added by other agents in this run are not
  in that list (`V3AT1QnInn.lean` calls `inv3V3_of_parts`).
  - `Inv3V3.adsx`, `.aus`, `.tp1`, `.tplosx`: read by `V3Main.qn_carrierV3` only.
  - `Inv3V3.tp1w`, `.tploq`, `.auw0`, `.trigs`, `.tplon`, `.adn0`: read by no declaration.
  - `Inv3V3.mk`: `WfExQ1.Inv3V2A.toV3`, `WfExQ2.inv3V3_of_parts`. `Inv3V3.casesOn`: no user.
  - `inv3V3_of_parts`: `V3Main.expOutV3_of_core`, `V3Main.t2_carrierV3`, `V3Main.t2_carrierV3U`, `V3Main.take_inv`,
    `WfExQ2.expStepQ_V3`, `WfExQ7.expStepQ_V3X`, `WfExQ8.expStepQ_V3Y`, `WfExQ10.expStepQ_V3s`,
    `WfExQ11.expStepQ_V3f`.
  - `FrameAtN`: the five of these that are in `WfExQ*`, and `WfExQ3.frameAtN_of_glob`, `WfExQ9.expStepQ_V3r`,
    `WfExQ9.qr_chainV3`, `WfExQ10.qr_chainV3s`, `WfExQ11.qr_chainV3f`, `QRStepChain.qr_chainV3f_step`,
    `QRCanonicalChain.qr_chainV3f_tail`, `V3Main.qr_carrierV3`, `V3Main.qr_carrier_stepV3`,
    `V3Main.qr_carrier_tailV3`.
  - `HFrameV3` is mentioned by 131 declarations; all but the ones named here only pass it on.
- `qn_carrierV3_of_inputsL` (`V3AFrTP1L.lean`, green): the step `t = 1`, `q ≠ r` from `StepCtx3 M ρ rk` and
  `QNFrameInputsL M ρ rk` = `TP1LeafS`, `TPLoSX`, `AbsDSX`, `AbsUS` of `M`. It reads `ph` and no frame field of the
  invariant.
- `draft_refactor_defs.lean` (green): with the imports of `WfExQ2.lean` only, the invariant without the ten
  fields, `inv3V3_of_parts` without the frame arguments, `TP1LeafS`, `QNFrameInputsL` and the restated `HFrameV3`
  of edit 2 typecheck.

## The edits

1. `WfExQ1.lean`: remove the ten fields `adsx`, `aus`, `tp1`, `tplosx`, `tp1w`, `tploq`, `auw0`, `trigs`, `tplon`,
   `adn0` from `Inv3V3`; shorten `Inv3V2A.toV3` accordingly.
2. `WfExQ2.lean`: `inv3V3_of_parts` loses the arguments `F`, `hTP`, `hTPW`. `FrameV3` and `FrameAtN` are no longer
   needed. Move the definitions `TP1LeafS`, `QNFrameInputsL` here (they use `CL`, `stB`, `CPairG`, `DepX`, `drop1`,
   `AbsDSX`, `TPLoSX`, `AbsUS`, all defined before this file) and redefine

   `HFrameV3 : Prop := ∀ M ρ rk, Std M → M ≠ SRO → M ≠ [] → Inv3V3 M ρ rk →`
   `  (∀ j, 1 ≤ j → j < M.length → Inv3V3 (M.take j) (drop1 M j rk) rk) → QNFrameInputsL M ρ rk`.

   Keeping the name keeps the 131 declarations that pass `hF` on unchanged. The drop relation `DropV3` is defined
   later (`V3TakeV3.lean`); if a proof needs it as a hypothesis here, its definition has to move before this file.
3. The callers of `inv3V3_of_parts` (list above): delete the line `obtain ⟨F, hTP, hTPW⟩ := hF …` (or `hFr …`) and
   the three arguments. `last_inv`, `expOutV3_of_core`, `t2_carrierV3U` keep the parameter `hF` unused, so that
   their callers do not change.
4. The declarations with a parameter of type `FrameAtN …` (list above): remove the parameter and the argument at
   the call; `WfExQ3.frameAtN_of_glob` is deleted.
5. `V3QNCarrierV3.lean`: `qn_carrierV3` takes `hF : HFrameV3` and gets the four facts from
   `hF M ρ rk C.std C.ne C.nonempty C.I C.pre`; its body is that of `qn_carrierV3_of_inputsL`, which needs
   `t1_main_vlocSX3L` (`V3AFrTP1S.lean`, `V3AFrTP1L.lean`). Its caller `expOut1_of_step_inputs` has `hF`.
6. `V3AFrSplit.lean`, `V3AFrStep.lean`, `V3AFrMain.lean` speak of the present `HFrameV3`; after the edit they are
   obsolete except `lt_fsD_app`, `TP1LeafPfx`, `seedGeE_of_ctx`, `tp1LeafS_of_pfx`.

## After the edits

`HFrameV3` is a statement at a step of the induction, of the same kind as `HQNInputsV3` (`t1-qn-inputs`): the four
facts `TP1LeafS`, `TPLoSX`, `AbsDSX`, `AbsUS` at a matrix `M` with `Inv3V3` of `M` and of its prefixes. Its parts
`frame-unused` and `frame-leaf` (`TP1LeafG` at the index `ψ_μ(1)`) are gone. What is known about the four facts
is in `frame-qn` and `frame-leaf`.
