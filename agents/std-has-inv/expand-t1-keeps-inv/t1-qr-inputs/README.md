[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t1-qr-inputs

the local inputs of `t = 1`, `q = r` (`HQRInputsStepV3`)

Status: 🚨 open

## Lemma

At a step of type `t = 1` with `P_0(x) = r`, the bundle `QrInputsStepV3 M ρ r L d0` holds (`d0 = e0(x) − e0(r)`):

- `ua` (`UAwRA`): the absorption at `x − 1`, as a condition on the components at every level,
- `loc` (`QrLocStepV3`): the local comparisons of the `DQ` engine, five conjuncts,
- `vsf` (`VSFResQ`): the residual of `VSmallF` at the changed children, at the new values.

Lean: `HQRInputsStepV3`, `QrInputsStepV3`, `QrLocStepV3` (`V3QRStepV3.lean`), `UAwRA` (`WfSdP7.lean`), `VSFResQ` (`WfExQ10.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- The fields and the places that use them (read from `V3QRStepV3.lean`, `WfSdP7.lean`, `WfQrH5.lean`, `WfExQ7.lean`, `WfExQ10.lean`, `V3LBT1.lean`):

  | Field | Statement | Used by |
  |---|---|---|
  | `ua` | for `i = x − 1` with `upg M i = some k`, `v(k) = V + W`, `V = v(P_1 i)`, `W ≠ 0`: either every summand `s < W` of `V` satisfies `s ◁ W` (strong), or every component of `V + 1` at every level is `≤ Ω_{V+1}` or below a component of `v(i)` at the same level (`WCSA`) | `qr_carrier_stepV3` → `frameMapT1_takeG3`: the base `FrameMapT1 ∧ VrDomQ` at `M.take x`. It is read only at `i = r`, that is only when `L = 1` (the hypothesis is `r + 1 = r + L → …`) |
  | `loc` (a) | every `o` call `c ≤ x` of `D`: `∃ η tS, DQC η false (o_M(c)) (o_N(c)) tS` | `std_of_DQC` (standard form of the new values), `exDQX_of_loc`; the upper bound in the lower bound of `t = 1` (`hEngPath_of`, `V3LBT1.lean`) |
  | `loc` (b) | every `v` call `i < x` of `D`: `∃ η tS, DQC η true (v_M(i)) (v_N(i)) tS` | the same |
  | `loc` (c) | every pair `(i, c)` of `o` calls of `D` with `c` a child of `i` (counted or not): `FStep`, that is `∃ η′, DQ η′ false (ψ_v(spArg v pre o_M(c))) (ψ_v(spArg v pre o_N(c)))` with `v = v_M(i)`, `pre` the state before `c` | `qr_chain_step` → `qr_chainG` → the `DQ` engine `qr_engineDQ2` (the `o` frame) |
  | `loc` (d) | every `v` call `i` of `D` with row 2 zero and `upg M i = some k`: `last v_M(k)` and `last v_N(k)` are single terms, and `DQ η true (v_M k) (v_N k)` implies `DQ η false` of the last summands, for every `η` | the engine (the upgrade frame) |
  | `loc` (e) | every bump `v` call `i` of `D`, with last child `j` the bump child and `k` the last child of `j`, `o(k) ∈ D`: `bumpW` and the new bump term are single terms, and a `DQ` witness for `o(k)` gives one for the bump term | the engine (the bump frame) |
  | `vsf` | for every frame `(i, c)` of `M` below `x` with `c` counted and `v(c) ∈ D`: every component of `v_N(c)` at the level `v_M(i)` is `≤ Ω_{v_N(c)}` or `≤` the state before `c` | `expStepQ_V3f` → `expStepQR_vsmallF` (`VSmallF` at `M[n]`) |

- `loc` is quantified over every valuation `ρP` of `M[n-1]` and `σ` of `M[n]` (with `ρP.o r < o(x)`, `ρP.o r ≠ 0`); it has `Cons` of `σ` only, not `Good3`, and no agreement of `σ` with a glue. The engine cannot be run without `loc`, so the device used for `q ≠ r` (running the engine with another carried property, `t1-qn-inputs`) is not available here.
- Measured before this run, all 86 sets (3,505,924 sources with `q = r`, `n = 2, 3`; `tmp/codex/inv3v3_frame_qn_full_20261101.jsonl`): `ua` 8,538 weak cases, 0 failures; `vsf` 4,097,430 instances, 0 failures; `loc` (a) 59,863,134 calls and (b) 4,988,634 calls, a `DQC` witness was found for every call (index `η` = the chain term at the lift of the call; the search cap was never reached).
- `loc` (c), (d), (e) had no completed measurement before this run: the probe `tmp/codex/inv3v3_qrstep_audit_20261101.py` was written and never produced its output file.
- Measured in this run (`probe_qr.py`), 0 failures and 0 unresolved cases in every line:

  | | capped sample (`probe_qr_cap6000.log`: first 6,000 matrices of each of the 79 sets below 100 MB, 352,927 matrices) | four whole sets (`probe_qr_4sets_full.log`: `std_a`, `graftH`, `graftR`, `graftU`, 165,003 matrices) | seven whole sets (`probe_qr_7sets_full.log`: `d3s`, `deep2`, `deep3`, `graftD`, `graftE`, `graftF`, `graftG`, 464,835 matrices) |
  |---|---|---|---|
  | sources with `q = r` | 48,332 (`L = 1`: 26,838, `L ≥ 2`: 21,494) | 27,363 (`L = 1`: 10,899, `L ≥ 2`: 16,464) | 82,041 (`L = 1`: 57,086, `L ≥ 2`: 24,955) |
  | `ua`, cases with an upgrade at `x − 1` | 14,152; weak 2,275 (`L = 1`: 1,159, `L ≥ 2`: 1,116) | 5,497; weak 216 (`L = 1`: 173, `L ≥ 2`: 43) | 31,635; weak 5,797 (`L = 1`: 5,391, `L ≥ 2`: 406) |
  | `loc` (a), (b): strict decrease | 922,328 `o` calls, 103,918 `v` calls | 398,886 and 92,424 | 2,778,112 and 268,090 |
  | `loc` (c): `FStep` witness found | 825,664 frames | 344,160 frames | 2,614,030 frames |
  | `loc` (d): single terms; transfer to the last summand | 18,808 calls; 49,022 pairs (call, `η`) with the antecedent, of 546,223 tested | 30,406; 77,275 of 1,050,979 | 46,556; 197,693 of 1,349,532 |
  | `loc` (e): single terms and `DQ` witness | 85,110 calls | 62,018 calls | 221,534 calls |
  | `vsf` | 85,110 instances | 62,018 instances | 221,534 instances |

- In the run on the seven whole sets the list of candidate indices `η` was cut at its cap in 39 searches (0 in the other two runs); a witness was found in each of them.
- In every measured frame the witness of `FStep` and of the bump term is found with the index `η′ = 0`. Reading of the definitions (not checked in Lean): `DQ.mk` allows any re-exposed summands `Q` below the old last summand, and `fsD(Ω_{μ+1}, 0) = 0` at the leaf, so `DQ 0` only says that the new term follows the rightmost path of the old one, with the leaf `Ω_{μ+1}` replaced by smaller summands.
- `ua`: in every measured case the target `k` of the upgrade of `x − 1` is a proper row-0 ancestor of `r` (never `r`, never `x`). The field is asked for every `L`, and the weak case occurs for `L ≥ 2` as well (1,116 in the capped sample), although the consumer reads only `L = 1`.
- The field `loc` contains the comparison (`DQC`) that the lower bound of `t = 1` uses as its upper bound at the frame of the parent of the leaf (`hEngPath_of`, `V3LBT1.lean`).
- Earlier forms of `loc` were false (`V3QRLocFalse.lean`: the form quantified over every decomposition of the new argument, at the 3-column matrix `(0,0,0)(1,1,0)(2,2,0)`); the present form asks `FStep` directly.
- Routes that were considered in this run and are blocked (read from the signatures; nothing was written in Lean):
  - `loc` (c) at the counted frames from `loc` (a): for a frame `(i, c)` with `c` the counted child in `D` and `v(i) ∉ D`, `FStep` is `DQ` between `o_M(i)` and `o_N(i)`, if `o_N(i) = ψ_{v(i)}(spArg(v(i), pre, o_N(c)))` with the old `v(i)` and the old state. That identity needs the agreement of `σ` with `ρ` off `D`, which is a result of the engine and does not follow from `Cons` of `σ` alone. The frames at the children of `D` that are not counted (a bump child whose `o` is in `D`) would remain.
  - the case where the valuation of `M[n]` is the `fsD` glue, through the old `q = r` engine (`qr_final4SGD2`, `WfSdP5.lean`): it takes `TPLoWAt`, `AbsUWL`, `AbsDWAt`, `AbsDN`, which are not fields of `Inv3V3` (they are false at some standard matrices), and there is no characterization of the sources where the glue is exact (for `q ≠ r` this is "no bad call").
  - `vsf` through `vsf_frameS` (as for `q ≠ r`): it is stated for the `fsD` glue.
- No proof of a field was attempted in this run. The three fields are statements about values. `loc` is the content of the `DQ` engine: a proof has to show, by induction along `D`, that a `DQ` relation at a child gives one at the frame; the frame lemma for the triggered argument case (`WfQrH2.frame_step_reduce`, `trigN_of_pre`) needs the conditions "the state is at most the unchanged part of the argument" and "the new last summand is nonzero", which are not derived.
- `vsf` for `q ≠ r` without bad calls is proved (`vsf_frameS` with `PassRootRes`, `V3AT1QnCarry.lean`), because there the new values are `fsD` of the old ones. For `q = r` the new values are `DQ` images with re-exposed summands; `vsf_frameS` does not apply as it is.
