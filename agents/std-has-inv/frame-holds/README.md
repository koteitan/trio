[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# frame-holds

the frame fields of the last column and the leaf conditions hold at every standard matrix (`HFrameV3`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

For every standard `N` (`≠ SRO`, `≠ []`) and every `σ`, `rk` with `Cons N σ`, `Rk N rk`, `Good3 N σ`:

- `FrameV3 N σ rk`: the eight frame fields of the last column `x` of `N`, all for the type `t = 1`
  (row 1 of `x` nonzero, row 2 zero, `r = P_1(x)`, `q = P_0(x)`):
  - `q ≠ r`: `adsx` (`AbsDSX`), `aus` (`AbsUS`), `tplosx` (`TPLoSX`),
  - `q = r`: `tploq` (`TPLoQ`), `auw0` (`AbsUW0`), `trigs` (`TrigS0`), `tplon` (`TPLoN`), `adn0` (`AbsDN0`),
- `TP1LeafG N σ`: the condition on the limit leaves of a cut (`s < fsD(k, η)`), at every frame of `N`,
- `TP1WLeafG N σ`: there is no successor leaf, and the condition on the limit leaves at `η = 1`.

`hFrameV3_iff_parts` (`V3AFrSplit.lean`): `HFrameV3 ↔ HFrameQN ∧ HFrameLeaf ∧ HFrameUnused`, the three children.

Lean: `HFrameV3`, `FrameV3` (`WfExQ2.lean`), `TP1LeafG`, `TP1WLeafG` (`V3TP1CutG.lean`),
`hFrameV3_of_parts`, `hFrameV3_iff_parts`, `hFrameV3_of_pfx` (`V3AFrSplit.lean`)

## Tree

- 🚨 [frame-qn](frame-qn/README.md) — the three fields of the frame `t = 1`, `q ≠ r` hold at every standard matrix (`HFrameQN`)
- 🚨 [frame-leaf](frame-leaf/README.md) — the limit leaves of a cut satisfy `s < fsD(k, η)` at every standard matrix (`HFrameLeaf`)
- 🚨 [frame-unused](frame-unused/README.md) — the six fields that no theorem reads (`HFrameUnused`): to be removed from `Inv3V3`, not proved

## Points

- **Which fields are read.** Measured in Lean on the two top theorems (`draft_deps.lean`, `draft_deps2.lean` in this
  directory, both green; 13,841 constants are reachable from `translation_order_res30` and
  `translation_surj_res39`):
  - `Inv3V3.adsx`, `Inv3V3.aus`, `Inv3V3.tplosx`, `Inv3V3.tp1` are read by exactly one theorem,
    `V3Main.qn_carrierV3` (the expansion step `t = 1`, `q ≠ r`), which passes them to `WfQnA18.t1_main_vlocSX3`.
  - `Inv3V3.tploq`, `Inv3V3.auw0`, `Inv3V3.trigs`, `Inv3V3.tplon`, `Inv3V3.adn0`, `Inv3V3.tp1w` are read by no
    reachable theorem. `Inv3V3.casesOn`, `Inv3V3.rec`, `Inv3V3.recOn` are not reachable, and no reachable theorem
    contains a primitive projection out of `Inv3V3` or `FrameV3`. The `q = r` engine (`qr_carrierV3`,
    `qr_carrier_stepV3`) only passes these fields on to the invariant of `M[n]`.
  - `FrameV3.mk` is used by no theorem: a `FrameV3` is only ever obtained from `HFrameV3` or `FrameAtN`.
- **Where the read fields are used** (read in the source of `WfQnA18.t1_main_vlocSX3`): at the matrix `M` that is
  expanded, in its last-column frame. `TP1C` is used only through `WfQnH3.hW_of_TP1_0`, at frames `(i, c)` with
  `i < x`, `c` counted, `i` and `c` both in `D` (`DepX M x true`). `AbsDSX` through `hADζX_of_absDSX`, `AbsUS`
  through `hAUζ_of_absUS`, `TPLoSX` through `tplB_of_tpLoSX`.
- **Where `HFrameV3` is applied** (grep): `last_inv` (`N = M.take x`, the drop valuation), `expOutV3_of_core` and
  `t2_carrierV3U` (`N = M[n]`), `WfExQ3.frameAtN_of_glob` (`N = M[n]`, `t = 1`, every valuation). At these places
  the fields are only stored into `Inv3V3 N`.
- **Route that follows from this** (not carried out: it needs edits of existing files).
  1. Remove the six unread fields from `Inv3V3`, the five frame fields from `FrameV3`, and `TP1WLeafG` from
     `HFrameV3` and `FrameAtN`. Then `frame-unused` disappears.
  2. The four read fields are needed only as inputs of the step `t = 1`, `q ≠ r` at `M`, where `StepCtx3 M ρ rk`
     is available. Asked there (as further fields of `HQNInputsV3`, the lemma `t1-qn-inputs`) instead of at every
     standard `N`, they may use `Inv3V3` of `M` and of its prefixes and the drop relations without circularity.
     In the present form this is not possible: `inv3V3_res30` is proved from `HFrameV3`, so a proof of `HFrameV3`
     can use only `Std N`, `Cons`, `Rk`, `Good3`.
- **Measurement of the present forms, field by field** (`probe_fields.py`; the Lean forms are those of
  `tmp/wf/WfExQ/audit3.py`, `tools/probe_frame7.py`, `tools/probe_trigs0.py`, `tools/probe_leafg.py`).
  Capped run: 6,000 random matrices from each of the 79 sets below 100 MB, 352,923 matrices below SRO
  (`cap6000.json`). Failures: 0 in every field. Instances:

  | Field | Instances | Matrices with an instance |
  |---|---|---|
  | `adsx` | 212,833 (3,360 hold by the bad-shape disjunct) | 62,765 |
  | `aus` | 39,954 | 20,665 |
  | `tplosx` | 458,103 (6,720 hold by the bad-shape disjunct) | 80,612 |
  | `TP1LeafG` | 250 | 189 |
  | `TP1WLeafG`, limit leaves | 212 | 160 |
  | `TP1WLeafG`, successor leaves | 0 | 0 |
  | `tploq` | 386,042 | 20,220 |
  | `auw0` | 1,121 | 568 |
  | `trigs` | 5,254 | 5,254 |
  | `tplon` | 22,574 | 5,853 |
  | `adn0` | 11,596 | 3,234 |

  130,016 of the sampled matrices have a frame `t = 1`, `q ≠ r`.
- The earlier probes `tools/probe_hframe.py`, `tools/probe_frame7.py`, `tools/probe_leafg.py` are for the earlier
  forms `HFrameV2`, `HLeafV2`.
- Files here: `probe_fields.py` (the measurement; `LIVEONLY=1` measures only the read fields), `dump.py` (prints
  the values, `D`, the seed and the instances of one matrix), `draft_deps.lean`, `draft_deps2.lean` (the use of the
  fields), `cap6000.json`, `cap_cls.json`, `full_small_live.json` (results), `sets_small.txt` (the 79 sets).
- **Which fields need that `N` is standard** (`probe_struct.py`, `probe_nonstd.py`: the fields on non-standard
  matrices below SRO that have every structural field of `SInv`, `SInvX`; "carried" = the value fields `cons`,
  `good`, `rank`, `vs`, `fc`, `fo`, `kd`, `td`, `ph`, `fc3`, `vra`, `rootS`, `rootP` of `Inv3V3`, checked by
  `tmp/wf/WfInvX/audit.py`):
  - `adsx`, `aus`, `tplosx`: 0 failures on every non-standard matrix tested, also where carried fields or `Good3`
    fail. All 795,960 non-standard structurally valid matrices up to 8 columns (`struct8.json`; instances 2,841,
    34, 8,262) and the mutations of standard matrices up to 40 columns (`nonstd_t1.json`, `nonstd_bad.json`,
    `nonstd_leaf.json`; 27,835 non-standard matrices; instances 8,156, 163, 26,944). So these three fields are not
    known to need the history of `N`.
  - `TP1LeafG` needs that `N` itself is standard. It is false on the 21-column matrix
    `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(4,2,0)(5,3,1)(6,3,1)(7,3,0)(5,3,1)(6,3,1)(7,1,0)`,
    which is not standard, has every structural field and every carried field, and whose proper prefixes are all
    standard (`i = 8`, `c = 12`, `s = ω^2`, `k = Ω_1`, `fsD(k, η) = ω`). See `frame-leaf`.
  - Of the unread fields, `tploq`, `tplon`, `adn0` had 0 failures on the non-standard matrices; `trigs` and both
    parts of `TP1WLeafG` fail on non-standard matrices (`trigs`, in `struct8.json`, only where `Good3` fails).
- **The seed.** For `q ≠ r` the seed `o_{N.take x}(r)` is at least `E_μ = ψ_μ(Ω_{μ+1})`: 130,016 of 130,016 frames
  (`cap6000_live.json`), and proved at a step of the induction, `seedGeE_of_ctx` (`V3AFrStep.lean`, from
  `seed_arg_ge`). The three fields with the seed replaced by `E_μ` are **false** on standard matrices; see
  `frame-qn`.
- `V3AFrStep.lean`: `qn_carrierV3_of_inputs` is `qn_carrierV3` with the four read facts (`QNFrameInputs`:
  `TP1C`, `TPLoSX`, `AbsDSX`, `AbsUS` of `M`) as an explicit hypothesis; it reads no frame field of the invariant.
  This is the form the step takes after the route above.
- `V3AFrTP1S.lean`: `t1_main_vlocSX3S`, `qn_carrierV3_of_inputsS`. The step `t = 1`, `q ≠ r` needs `TP1` only at
  the seed and only at the frames of `D` (`TP1S`), not `TP1C` at the index `ψ_μ(1)`. So after the route above the
  inputs of the step are `QNFrameInputsS` = `TP1S`, `TPLoSX`, `AbsDSX`, `AbsUS`, four statements of one kind ("a
  comparison made by the evaluator of `M` is unchanged when the hole `Ω_{μ+1}` is replaced by the seed"), and
  `TP1LeafG`, the only part that is known to need the history of `N`, is not among them.
