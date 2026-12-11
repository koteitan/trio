[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# frame-holds

the frame facts of the step `t = 1`, `q ≠ r` hold at every standard matrix with the invariant (`HFrameV3`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

Since 2026-11-17 (codex task 11; `refactor.md`): for every standard `M` (`≠ SRO`, `≠ []`) and every `ρ`, `rk` with `Inv3V3 M ρ rk` and `Inv3V3` of every prefix `M.take j` with its drop valuation: `QNFrameInputsL M ρ rk`, that is `TP1LeafS`, `TPLoSX`, `AbsDSX` and `AbsUS` at the last column `x` of `M` (row 1 of `x` nonzero, row 2 zero, `r = P_1(x)`, `P_0(x) ≠ r`). Its only user is `qn_carrierV3` (the step `t = 1`, `q ≠ r`), through `qn_carrierV3_of_inputsL`.

Before that date `HFrameV3` asked the eight frame fields of the last column (`FrameV3`) and the leaf conditions `TP1LeafG`, `TP1WLeafG` at every standard matrix, and `Inv3V3` carried ten frame fields: `adsx`, `aus`, `tp1`, `tplosx` (read only by `qn_carrierV3`) and `tp1w`, `tploq`, `auw0`, `trigs`, `tplon`, `adn0` (read by no declaration). They were removed; `Inv3V3` has 13 fields.

Lean: `HFrameV3` (`WfExQ2.lean`, namespace `Ytosk.WfExQ2`), `QNFrameInputsL`, `TP1LeafS` (`WfExQ2.lean`, namespace `Ytosk.AFr`), `qn_carrierV3` (`V3QNCarrierV3.lean`), `qn_carrierV3_of_inputsL` (`V3AFrTP1L.lean`)

## Tree

- 🚨 [frame-qn](frame-qn/README.md) — the three fields of the frame `t = 1`, `q ≠ r` hold at every standard matrix (`HFrameQN`)
- 🚨 [frame-leaf](frame-leaf/README.md) — the limit leaves of a cut satisfy `s < fsD(k, η)` at every standard matrix (`HFrameLeaf`)

## Points

- On the sibling-duplication family (2026-11-20; `agents/std-has-inv/make_sibdup_family.py`, 196,645 standard matrices; `probe_fields.py` with `LIVEONLY=1`, log `fields_sibdup.log`): the live fields have 0 failures; only the unrestricted form `holedom`, known to be false, fails (7 times; 80 times on `std_b`).
- On the long matrices (2026-12-11; the 3,937,916 standard matrices of 15 to 20 columns of the three `gen_beam` sets, in 17 chunks; `probe_fields.py` with `LIVEONLY=1`, log `fields_beam_long.log`): the live fields have 0 failures (`adsx` 61,616 cases, `aus` 3,228, `leaf` 3, `tp1D` 1,797,851); only the unrestricted form `holedom` fails (2,560 of 44,503).
- 2026-11-17: the former child `frame-unused` (the six fields that no declaration read) was removed with the fields themselves; its README is in the git history. The children are now the parts of `QNFrameInputsL`: `frame-qn` (`TPLoSX`, `AbsDSX`, `AbsUS`) and `frame-leaf` (`TP1LeafS`). The points below speak of the former `HFrameV3`.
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
  expanded, in its last-column frame. `AbsDSX` through `hADζX_of_absDSX`, `AbsUS` through `hAUζ_of_absUS`, `TPLoSX`
  through `tplB_of_tpLoSX`. `TP1C` is used once, through `WfQnH3.hW_of_TP1_0`: at the frames `(i, c)` with `i < x`,
  `c` counted, `i` and `c` both in `D` (`DepX M x true`), to get `B < fsD(y, gamS μ b_r seed m)` for every `m` by
  monotonicity in the index.
- **Where `HFrameV3` is applied** (grep): `last_inv` (`N = M.take x`, the drop valuation), `expOutV3_of_core` and
  `t2_carrierV3U` (`N = M[n]`), `WfExQ3.frameAtN_of_glob` (`N = M[n]`, `t = 1`, every valuation). At these places
  the fields are only stored into `Inv3V3 N`.
- **The step needs less than the fields** (Lean, green; each theorem is the proof of the original with one
  hypothesis exchanged):
  - `qn_carrierV3_of_inputs` (`V3AFrStep.lean`): `qn_carrierV3` with `TP1C`, `TPLoSX`, `AbsDSX`, `AbsUS` of `M` as
    an explicit hypothesis (`QNFrameInputs`); no frame field of the invariant is read.
  - `t1_main_vlocSX3S`, `qn_carrierV3_of_inputsS` (`V3AFrTP1S.lean`): `TP1C` replaced by `TP1S`, the comparison
    `B < fsD(y, seed)` at the frames of `D` only.
  - `t1_main_vlocSX3L`, `qn_carrierV3_of_inputsL` (`V3AFrTP1L.lean`): `TP1S` replaced by `PH3cG` (a carried field
    of `Inv3V3`) and `TP1LeafS`, the limit leaves of a cut at the seed at the frames of `D`: `s < fsD(k, seed)`.
    The inputs are then `QNFrameInputsL` = `TP1LeafS`, `TPLoSX`, `AbsDSX`, `AbsUS`: four statements of one kind,
    "a comparison made by the evaluator of `M` keeps its result when the hole `Ω_{μ+1}` is replaced by the seed".
  - `tp1LeafS_of_pfx_ctx` (`V3AFrMain.lean`): at a step, the shape form `TP1LeafPfx` gives `TP1LeafS`.
  - `absUS_hole_of_dom`, `absDSX_hole_of_dom` (`V3AFrHole.lean`): at a step, `AbsUS` and `AbsDSX` at the calls whose
    absorbing term is the hole `Ω_{μ+1}` follow from a domination of components (`HoleDomU`, `HoleDomB`; measured,
    not proved; see `frame-qn`).
- **Which statements need that `N` is standard** (`probe_struct.py`, `probe_nonstd.py`, `probe_lastcol.py`:
  non-standard matrices below SRO that have every structural field of `SInv`, `SInvX`; "carried" = the value
  fields `cons`, `good`, `rank`, `vs`, `fc`, `fo`, `kd`, `td`, `ph`, `fc3`, `vra`, `rootS`, `rootP` of `Inv3V3`,
  checked by `tmp/wf/WfInvX/audit.py`). The non-standard matrices come from four searches: all 795,960
  structurally valid ones up to 8 columns (`struct8.json`); 31,632 mutations of standard matrices up to 45 columns
  (`nonstd_t1.json`, `nonstd_bad2.json`, `nonstd_leaf2.json`, `nonstd_aus.json`), 1,881 of them with every carried
  field; 32,615 matrices `S ++ [x]` with `S` standard and `x` any column that keeps the structural fields
  (`lastcol.json`, seeds from 24 sets), 1,778 of them with every carried field; 22,257 mutations of 200 of the
  non-standard matrices with every carried field found by the second search (`gen2.json`), 12,074 of them with
  every carried field.
  - `TP1LeafG` (and `TP1C`) needs that `N` itself is standard; so do the two parts of `TP1WLeafG`, which each fail
    on a non-standard matrix with every carried field (`nonstd_leaf2.json`). `TP1LeafG` is false on the
    21-column matrix `N₁` = `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(4,2,0)(5,3,1)(6,3,1)(7,3,0)(5,3,1)(6,3,1)(7,1,0)`,
    which is not standard, has every structural field and every carried field, and whose proper prefixes are all
    standard (`i = 8`, `c = 12`, `s = ω^2`, `k = Ω_1`, `fsD(k, η) = ω`). On `N₁` the forms at the seed `TP1S` and
    `TP1LeafS` hold. See `frame-leaf`.
  - `adsx`, `aus`, `tplosx` need carried fields of `N`, and are not known to need more. `AbsDSX` and `TPLoSX` are
    false on the 11-column matrix `N₂` = `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,1,0)(2,1,0)(3,2,1)(4,2,1)(5,1,0)`,
    built by hand: it is not standard, has every structural field and `cons`, `rank`, `good`, and fails `vs`,
    `fc3`, `vra` (`v(1) = ψ_0(Ω_{Ω_1})` is above the seed `ψ_0(Ω_{v(1) + ω^2})`; `i = 8` for `AbsDSX`, `c = 1`
    and `c = 7` for `TPLoSX`). On the non-standard matrices with every carried field there is no failure
    (mutations: instances 1,397, 524, 3,145; `S ++ [x]`: 281, 34, 884; second generation: 13,222, 5,852, 24,559).
    The searches found no failure on the other non-standard matrices either (instances: up to 8 columns 2,841,
    34, 8,262; mutations 25,701, 10,666, 48,965; `S ++ [x]` 27,797, 4,606, 70,387; second generation 27,842,
    11,631, 53,307): a failure needs a shape like `N₂`, which they did not reach.
  - `TP1S`, `TP1LeafS` (the forms at the seed that the consumer needs) need carried fields too. `TP1S` is false on
    the 12-column matrix `N₃` = `(0,0,0)(1,1,1)(2,1,0)(3,2,1)(4,1,0)(5,2,1)(6,0,0)(6,0,0)(5,2,0)(3,1,0)(4,2,1)(5,2,0)`
    (`i = 2`, `c = 9`): not standard, its 11-column prefix is standard, `ph` is the only carried field that fails.
    On the non-standard matrices with every carried field there is no failure (mutations: `TP1S` 1,655 instances,
    `TP1LeafS` 206; `S ++ [x]`: `TP1S` 2,059; second generation: `TP1S` 18,180, `TP1LeafS` 1,219), while
    `TP1LeafG` fails there 45 times. `TP1LeafS` had no failure on
    the non-standard matrices with `Good3` (565 instances) and fails without `Good3` (180 of 852).
  - So the four inputs `TP1LeafS`, `TPLoSX`, `AbsDSX`, `AbsUS` are candidates for a proof from `Inv3V3` of the
    matrix itself (the carried fields), without its history; `TP1LeafG` is not.
  - Of the unread fields, `tploq`, `tplon`, `adn0` had 0 failures on the non-standard matrices; `trigs` and both
    parts of `TP1WLeafG` fail on non-standard matrices (`trigs`, in `struct8.json`, only where `Good3` fails).
- **Route that follows from this** (not carried out: it needs edits of existing files; the edits are listed
  declaration by declaration in [refactor.md](refactor.md)).
  1. Remove from `Inv3V3` the ten fields `adsx`, `aus`, `tp1`, `tplosx`, `tp1w`, `tploq`, `auw0`, `trigs`,
     `tplon`, `adn0`. Then `FrameV3`, `FrameAtN`, `HFrameV3` and the two leaf conditions are no longer needed to
     build `Inv3V3` (`inv3V3_of_parts` takes `CarryV3` and the fields proved from structure), and this lemma
     disappears from the top theorems.
  2. Use `qn_carrierV3_of_inputsL` in place of `qn_carrierV3`, and ask `QNFrameInputsL M ρ rk` as a further input
     of the step `t = 1`, `q ≠ r` (the lemma `t1-qn-inputs`), where `StepCtx3 M ρ rk` is available. There a proof
     may use `Inv3V3` of `M` and of its prefixes and the drop relations without circularity. In the present form
     this is not possible: `inv3V3_res30` is proved from `HFrameV3`, so a proof of `HFrameV3` can use only `Std N`,
     `Cons`, `Rk`, `Good3`.
- **Measurement of the present forms, field by field** (`probe_fields.py`; the Lean forms are those of
  `tmp/wf/WfExQ/audit3.py`, `tools/probe_frame7.py`, `tools/probe_trigs0.py`, `tools/probe_leafg.py`; on 3,000
  matrices of `d3s` the instance counts of `aus`, `adsx`, `tplosx` agree with `tools/probe_inv2.py` and
  `audit3.py`). Failures: 0 in every field. Read fields: `cap40000_live.json`, at most 40,000 random matrices from each of the 79 sets below
  100 MB, 1,415,678 matrices below SRO, 528,081 of them with a frame `t = 1`, `q ≠ r`. Unread fields:
  `cap6000.json`, 6,000 from each of these sets, 352,923 matrices. Leaf pairs: also `leaf_full_small.json`, every
  matrix of the 79 sets (the shape form `TP1LeafPfx` has no exception in the 1,984 pairs), and
  `leaf_big_cap300000.json`, 1,974,273 matrices of the seven sets above 100 MB (250 pairs, no exception, no
  successor leaf). Two of the seven sets
  above 100 MB, 100,000 matrices each (`big_cap100000_live.json`: `graftA3`, `graftQ3`): `adsx` 622,601 instances,
  `aus` 29,468, `tplosx` 764,485, 0 failures, no leaf pair.

  | Field | Instances | Matrices with an instance |
  |---|---|---|
  | `adsx` | 851,756 (15,352 hold by the bad-shape disjunct) | 229,901 |
  | `aus` | 139,923 | 68,949 |
  | `tplosx` | 1,703,429 (30,704 hold by the bad-shape disjunct) | 310,427 |
  | `TP1LeafG` | 625 (377 at frames of `D`, `t = 1`, `q ≠ r`); on all 5,142,114 matrices of the 79 sets: 1,984 | 444; 1,363 |
  | `TP1C` at the frames of `D`, `t = 1`, `q ≠ r` | 3,024,564 | 503,494 |
  | `TP1WLeafG`, limit leaves | on all 5,142,114 matrices: 1,838 | 1,261 |
  | `TP1WLeafG`, successor leaves | on all 5,142,114 matrices: 0 | 0 |
  | `tploq` | 386,042 | 20,220 |
  | `auw0` | 1,121 | 568 |
  | `trigs` | 5,254 | 5,254 |
  | `tplon` | 22,574 | 5,853 |
  | `adn0` | 11,596 | 3,234 |

- **The seed.** For `q ≠ r` the seed `o_{N.take x}(r)` is at least `E_μ = ψ_μ(Ω_{μ+1})`: 528,081 of 528,081 frames
  (`cap40000_live.json`), and proved at a step of the induction, `seedGeE_of_ctx` (`V3AFrStep.lean`, from
  `seed_arg_ge`). The three fields with the seed replaced by `E_μ` are **false** on standard matrices; see
  `frame-qn`.
- The earlier probes `tools/probe_hframe.py`, `tools/probe_frame7.py`, `tools/probe_leafg.py` are for the earlier
  forms `HFrameV2`, `HLeafV2`.
- Files here: `probe_fields.py` (the fields on the matrices of a set; `LIVEONLY=1` measures only the read fields),
  `probe_struct.py` (all structurally valid matrices up to a length), `probe_nonstd.py` (mutations of standard
  matrices), `probe_rand.py` (random structurally valid matrices; few instances, not used for a claim), `dump.py`
  (the values, `D`, the seed and the instances of one matrix), `draft_deps.lean`, `draft_deps2.lean` (the use of
  the fields on the two top theorems), `draft_deps3.lean` with `deps3.log` (every declaration of the build that
  mentions them), `refactor.md` (the edits), the results `*.json` with their logs, `sets_small.txt` (the 79 sets),
  `sets_big.txt`, `run_big.sh` (the seven sets above 100 MB).
