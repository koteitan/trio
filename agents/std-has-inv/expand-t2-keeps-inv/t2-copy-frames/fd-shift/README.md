[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# fd-shift

`FrameDom` is preserved by the shift at each real copy frame (`FDshAt`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

At each copy frame `(a, Lv, cv)` of the expansion, with `pre = spArg(a, 0, ΣLv)`: if `cv = ψ_s(y)`, `V < s`, the trigger holds (`pre < y` and `Ω_a < ψ_s(y)`), and `FrameDom a pre s (H s y)`, then

`FrameDom (shf a) (sh pre) (shf s) (H (shf s) (sh y))`, where `sh = sh V V′`, `shf = shf V V′`.

Lean: `FDshAt` (`V3T2VSFC.lean`), `T2CopyK` (`V3RwClCopy.lean`), `qFCo_shK`, `FDCut.not_FDsh`. The reduction: `t2CopyK_FDshAt_of_in`, `hFD_of_in` (`V3ACpFFDIn.lean`), `hFD_res` (`V3ACpFChain.lean`). Without `hVD`: `qVRAshK_KVRA6`, `t2VRAK_KVRA6_of_in`, `hN_of_in3`, `hN_res4`, `hN_res5` (`V3ACpFCopyT.lean`; the steps in `V3ACpFNoVDom.lean`, `V3ACpFNoKA.lean`, `V3ACpFChain2.lean`), `inv3V3_resCpF`, `inv3V3_resCpF2`, `inv3V3_resCpF3` (`V3ACpFInv.lean`), `inv3V3_resCpF5`, `inv3V3_resCpF6` (`V3ACpFInv2.lean`)

## Tree

- 🚨 [fd-inputs](fd-inputs/README.md) — at a rewriting copy frame the components of `V′` and of `V` are dominated in `f(a)` (`FDIn`, narrowed to `FDInLow2`)

Depends on (not a child): [kag-prefix](../kag-prefix/README.md), [t2-below](../../t2-below/README.md), [c2-kids](../../c2-kids/README.md), [c2-root-rel](../../c2-root-rel/README.md)

## Points

- Fields and users. The statement has one conclusion. Its only user is `qFCo_shK` (`V3T2VSFC.lean`), called by `frameClosed_expand_t2KV3U` (`V3T2SmallV3U.lean`) at the guarded copy frames. The result is the field `fc` (`FrameClosed`) of `Inv3V3 (M[n])` (`t2_small_of_framesV3U4`, `hN_of4`).
- Reduction, proved in Lean (`hFD_res`, axioms `propext`, `Classical.choice`, `Quot.sound`): the hypothesis `hFD` of `translation_order_res30` follows from its hypotheses `hBXU2` (t2-below), `hK6` (c2-kids), `hC2R4` (c2-root-rel), `hAGP` (kag-prefix) and the new residual `T2CopyK FDIn` (fd-inputs).
  - The term lemma is `FDCopyRoot.frameDom_sh_root` (`V3FDCopyRoot.lean`, 2026-10-20; the V3 chain did not use it): `FDshAt` at one frame from `VDomF V V′ a`, the domination of the components of `V` at the levels `u ≤ V`, the condition `KG` at the level `V` when `a = V`, and the standard form of `ψ_a(pre)`.
  - `KG` at `a = V` comes from `T2VRAK KAG2` at the level `u = V` (it is a level of the column because `V = a`). The third alternative of `KAG2` is empty there (`a − V = 0`).
  - The standard form of `ψ_a(pre)` is `FrameOT` of `M[n − 1]` (`frameOT_expand_t2V3U`), which needs `T2BelowAtV3U` and `T2SeedFrames QFO`. The chain of the top theorem derives them from `hBXU2`, `hK6`, `hC2R4` (`chain_hBXU`, `chain_hFO` in `V3ACpFChain.lean`).
- With `FDIn` the users of the copy frames need less (proved in Lean: `V3ACpFNoVDom.lean`, `V3ACpFNoKA.lean`, `V3ACpFCopyT.lean`, `V3ACpFChain2.lean`). The input `hN` of the engines (`T2SmallV3`: the fields `VSmallF`, `FrameClosed`, `VSmallRAll` of `M[n]`) follows from three residuals of the copy frames, `T2CopyK FDIn`, `T2VRAK KG2T` (the second field of `KAG2`, asked under the trigger) and `T2VRACopyEsc3` ([esc-with-vra](../vra-copy-esc/esc-with-vra/README.md)), together with the seed residuals: `hN_of_in3`, and with hypotheses of `translation_order_res30` only, `hN_res4` (with `hSC`) and `hN_res5` (with the residuals of vra-seed-c). The hypothesis `hVD` ([v-dom](../v-dom/README.md)) and the first field of `hAGP` ([kag-prefix](../kag-prefix/README.md)) are not used. Reason: the transport `qVRAshK_KVRA3` reads `VDomU` and the first field `KA` of `KAG2` only after `cv = ψ_s(y)`, `V < s` and the trigger of the frame of `P`; at such a frame field 1 of `FDIn` gives `VDomU` and field 2 gives `KA` (`t2VRAK_KVRA6_of_in`, by `FDCopy.index_component_forward_or_old_root`). `hN` is the only user of `hFD`, `hCopy`, `hVD`, `hAGP` in the chain of the top theorem (`inv3V3_res`, `V3InvRes.lean`).
- The induction with the reduced list (`V3ACpFInv.lean`): `inv3V3_resCpF` is `inv3V3_res30` with `hFD`, `hCopy`, `hVD`, `hAGP` replaced by `FDIn`, `KG2T`, `T2VRACopyEsc3`; `inv3V3_resCpF2` also replaces `hSC` by the residuals of vra-seed-c; `inv3V3_resCpF3` takes `FDInLow2` in place of `FDIn`; `inv3V3_resCpF4` (`V3ACpFEsc4.lean`) takes `T2VRACopyEsc4` in place of `T2VRACopyEsc3`. The residuals of the copy frames in `inv3V3_resCpF4` are `FDInLow2`, `KG2T`, `T2VRACopyEsc4`. `inv3V3_resCpF5` (`V3ACpFInv2.lean`) is stated with the open leaves below fd-shift, vra-seed-c and vra-copy-esc: `FDInLow2`, `T2VRACDomT`, `T2VRASeedCLast2`, `T2VRACopyLev`, `T2VRACopyVp2`, together with `KG2T` and the hypotheses `hDI`, `hF`, `hAbsU`, `hSeeds`, `hQR`, `hQN`, `hBXU2`, `hSib3`, `hVF21`, `hK6`, `hC2R4`, `hQNd` of `translation_order_res30`; `inv3V3_resCpF6` takes `C1Lit`, `C1LevT` in place of `T2VRACDomT`. `inv3V3_resCpF7` (`V3ACpFVpKG.lean`) takes `T2VRACopyLev3` in place of `T2VRACopyLev` and `T2VRACopyVp2`: the level `V′` of the copy columns is covered by `KG2T`.
- Agent QN proved that the fields `VSmallRAll` and `FrameClosed` of `Inv3V3` fail at a standard matrix, so the hypotheses of `translation_order_res30` are jointly inconsistent (`../vra-qn-dom/README.md`, `AQN.Cex.res30_hyps_false`). The failures are at a seed frame `(r, Lc, q)` of the configuration qn. `FDshAt` is an implication between two instances of `FrameDom` and stays true where its premise fails; `FDIn` does not mention `FrameDom` and has 0 failures on the grafted matrices of that agent (fd-inputs). If the field `FrameClosed` is replaced by a weaker form of `FrameDom`, the term lemma `frameDom_sh_root` has to be proved again for that form; its inputs are the conditions of `FDIn`.
- The statement for arbitrary terms (`FDsh`) is false (`FDCut.not_FDsh`). It is asked only at the frames that occur in an expansion.
- `FDshAt` itself was measured with 0 failures on the 86 sets (18,750,120 frames, `tmp/claude/hn86_20261106.log`).
- The route by `frameDom_of_kind` fails in the form "the components of `f(s)` at every level `u ≤ f(a)` are `0`, below `sh pre`, below `Ω_{f(s)}` or below a component of `f(a)`" (its hypothesis `hs` for the frame of `N`). Measured with `probe_fd.py` (field SSA) on capped samples of the 79 sets below 100 MB (600 matrices of type `t = 2` per set, 71,373 frames): 150 of 2,204,987 components fail, all at levels that are not levels of the column. Smallest example: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,1,0)(4,1,1)(5,1,0)(6,2,1)(7,2,1)(8,2,0)(6,2,0)(7,3,1)(8,3,1)(9,1,0)(10,2,1)(11,2,1)(12,2,0)(8,3,0)(9,4,1)(10,4,1)(11,1,0)(4,1,1)`, `n = 2`, column 15 of `M[1]`, child 16, level `u = 0`. `FrameDom` holds there because it also accepts a component of the intermediate term `C`.
- `T2CopyK` gives `Good3` of `M[n − 1]` and no invariant of `M[n]`. A proof of `FDshAt` cannot read `PH3cG` or `VSmallRAll` of `M[n]`.
- `FDIn` is narrowed further in fd-inputs by term lemmas (`V3ACpFFDLow.lean`): only the levels `u < V` and only the summands of `V′` that are absorbed at the base of a descent remain (`FDInLow2`, `hIn_of_low2`).
- Probe: `probe_fd.py` in this directory (fields VDF, RT, KG, FOT, EDGE, SSA; the results are in fd-inputs).
