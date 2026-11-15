[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# frame-unused

the six fields that no theorem reads (`HFrameUnused`): to be removed from `Inv3V3`, not proved

Status: 🚨 open

## Lemma

For every standard `N` (`≠ SRO`, `≠ []`) and every `σ`, `rk` with `Cons N σ`, `Rk N rk`, `Good3 N σ`:
`TPLoQ N σ rk`, `AbsUW0 N σ rk`, `TrigS0 N σ rk`, `TPLoN N σ`, `AbsDN0 N σ rk` (the five fields of the last-column
frame `t = 1`, `q = r`) and `TP1WLeafG N σ` (it gives the field `tp1w` of `Inv3V3`).

`hFrameUnused_of_S` (`V3AFrMain.lean`) proves it from `HFrameUnusedS` and the shape form `HFrameLeafPfx` of
`frame-leaf`: `HFrameUnusedS` has the successor part `TP1WSucc` in place of `TP1WLeafG`.

Lean: `HFrameUnused` (`V3AFrSplit.lean`), `HFrameUnusedS`, `hFrameUnused_of_S` (`V3AFrMain.lean`), `TP1WSucc`,
`tp1WLeafG_of_pfx` (`V3AFrStep.lean`), `TPLoQ` (`WfExQ1.lean`), `AbsUW0`, `TPLoN` (`V3QRFinal4.lean`), `TrigS0`
(`V3TrigSeed.lean`), `AbsDN0` (`WfInvA1.lean`), `TP1WLeafG` (`V3TP1CutG.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- No declaration of the build reads the fields `tploq`, `auw0`, `trigs`, `tplon`, `adn0`, `tp1w` of `Inv3V3`.
  Verified in Lean: `../draft_deps3.lean` (green; all 844 roots of the committed `lakefile.toml`; output
  `../deps3.log`), and for the two top theorems `../draft_deps.lean`, `../draft_deps2.lean` (`Inv3V3.casesOn`,
  `Inv3V3.rec` are not reachable; there is no primitive projection). The fields are only produced and passed on.
- So this lemma is not to be proved. It disappears when the fields are removed from `Inv3V3`. That edit touches
  existing files and was not made here; the declarations to edit are listed in [refactor.md](../refactor.md).
- The statements are true on the measured sets: 0 failures in each of the six parts (`../cap6000.json`, 352,923
  matrices; instances: `tploq` 386,042, `auw0` 1,121, `trigs` 5,254, `tplon` 22,574, `adn0` 11,596, limit leaves of
  `TP1WLeafG` 212, successor leaves 0).
- `tp1WLeafG_of_pfx`: the limit part of `TP1WLeafG` follows from the shape form `TP1LeafPfx`. What is left of
  `TP1WLeafG` is `TP1WSucc` (no successor leaf `Ω_k` whose state side is below `k`): 0 instances on every matrix of
  the 79 sets below 100 MB (`../leaf_full_small.json`, 5,142,114 matrices; the limit part has 1,838 instances there,
  0 failures), and 0 instances on 1,974,273 matrices of the seven sets above 100 MB
  (`../leaf_big_cap300000.json`).
- On non-standard matrices (`../struct8.json`, all structurally valid matrices up to 8 columns): `tploq` (6,747
  instances), `tplon` (193), `adn0` (62) have no failure; `trigs` fails where `Good3` fails (5,236 of 24,702
  instances); `TP1WSucc` fails on matrices with `Good3` (29 instances, 29 failures). On non-standard matrices with
  every carried field of `Inv3V3` both parts of `TP1WLeafG` fail (`../nonstd_leaf2.json`: 1 failure each).
- The earlier stronger forms of these fields were false on standard matrices: `TPLoWs` (replaced by `TPLoQ`),
  `AbsDN` (replaced by `AbsDN0`, `WfReM4.not_absDN`), `AbsUWL` (dropped, `WfExQ12`), the unrestricted `TrigS`
  (replaced by `TrigS0`), `TPLoNAll` (replaced by `TPLoN`). A proof of the present forms would have to separate
  them from those.
