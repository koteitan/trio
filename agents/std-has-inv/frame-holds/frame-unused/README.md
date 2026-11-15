[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# frame-unused

the six fields that no theorem reads (`HFrameUnused`): to be removed from `Inv3V3`, not proved

Status: 🚨 open

## Lemma

For every standard `N` (`≠ SRO`, `≠ []`) and every `σ`, `rk` with `Cons N σ`, `Rk N rk`, `Good3 N σ`:
`TPLoQ N σ rk`, `AbsUW0 N σ rk`, `TrigS0 N σ rk`, `TPLoN N σ`, `AbsDN0 N σ rk` (the five fields of the last-column
frame `t = 1`, `q = r`) and `TP1WLeafG N σ` (it gives the field `tp1w` of `Inv3V3`).

Lean: `HFrameUnused` (`V3AFrSplit.lean`), `TPLoQ` (`WfExQ1.lean`), `AbsUW0`, `TPLoN` (`V3QRFinal4.lean`),
`TrigS0` (`V3TrigSeed.lean`), `AbsDN0` (`WfInvA1.lean`), `TP1WLeafG` (`V3TP1CutG.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- No theorem below the two top theorems reads the fields `tploq`, `auw0`, `trigs`, `tplon`, `adn0`, `tp1w` of
  `Inv3V3`. Verified in Lean: `../draft_deps.lean`, `../draft_deps2.lean` (green; the projections are not
  reachable from `translation_order_res30`, `translation_surj_res39`; `Inv3V3.casesOn`, `Inv3V3.rec` are not
  reachable; there is no primitive projection). The fields are only produced and passed on.
- So this lemma is not to be proved. It disappears when the six fields are removed from `Inv3V3`. That edit
  touches existing files and was not made in this directory. The places (grep):
  - `WfExQ1.lean`: the structure `Inv3V3` and the two bridges `Inv3V2A.toV3`, `Inv3V2.toV3`.
  - `WfExQ2.lean`: the structure `FrameV3` (remove `tploq`, `auw0`, `trigs`, `tplon`, `adn0`), `inv3V3_of_parts`
    (remove the argument `hTPW`), `FrameAtN` and `HFrameV3` (remove `TP1WLeafG`), `expStepQ_V3`.
  - The callers of `inv3V3_of_parts`, each after an `obtain ⟨F, hTP, hTPW⟩`: `V3EngineV3.lean:61`,
    `V3TakeV3.lean:51` (with `take_inv`, `last_inv`), `V3T2CarrierV3.lean:62`, `V3T2CarrierV3U.lean:63`,
    `WfExQ7.lean:55`, `WfExQ8.lean:235`, `WfExQ10.lean:240`, `WfExQ11.lean:271`, `V3AT1QnInn.lean:159`.
  - `V3AFrSplit.lean`: `HFrameUnused` and its use in `hFrameV3_of_parts`.
- The statements are true on the measured sets: 0 failures in each of the six parts (capped run of the parent
  directory, 352,923 matrices; instances: `tploq` 386,042, `auw0` 1,121, `trigs` 5,254, `tplon` 22,574, `adn0`
  11,596, limit leaves of `TP1WLeafG` 212, successor leaves 0).
- The earlier stronger forms of these fields were false on standard matrices: `TPLoWs` (replaced by `TPLoQ`),
  `AbsDN` (replaced by `AbsDN0`, `WfReM4.not_absDN`), `AbsUWL` (dropped, `WfExQ12`), the unrestricted `TrigS`
  (replaced by `TrigS0`), `TPLoNAll` (replaced by `TPLoN`). A proof of the present forms would have to separate
  them from those.
- `tp1WLeafG_of_pfx` (`V3AFrStep.lean`): the limit part of `TP1WLeafG` follows from the shape form `TP1LeafPfx`
  of `frame-leaf`. What is left of `TP1WLeafG` is its successor part `TP1WSucc` (no successor leaf `Ω_k` whose
  state side is below `k`): 0 instances on the standard matrices measured. It fails on non-standard matrices
  that have `Good3` (`../struct8.json`: 29 instances, 29 failures).
