[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# frame-holds

最後の列の枠の欄と葉の条件が、すべての標準形で成り立つ（`HFrameV3`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

標準形 `N`（`≠ SRO`、`≠ []`）と、`Cons N σ`・`Rk N rk`・`Good3 N σ` を満たす `σ`・`rk` について:

- `FrameV3 N σ rk`: `N` の最後の列 `x` の枠の 8 欄。どれも型 `t = 1`（`x` の行 1 が 0 でなく行 2 が 0、
  `r = P_1(x)`、`q = P_0(x)`）の枠についての欄である:
  - `q ≠ r`: `adsx`（`AbsDSX`）、`aus`（`AbsUS`）、`tplosx`（`TPLoSX`）
  - `q = r`: `tploq`（`TPLoQ`）、`auw0`（`AbsUW0`）、`trigs`（`TrigS0`）、`tplon`（`TPLoN`）、`adn0`（`AbsDN0`）
- `TP1LeafG N σ`: 切り口の極限の葉の条件（`s < fsD(k, η)`）。`N` のすべての枠について
- `TP1WLeafG N σ`: 後続の葉がないことと、`η = 1` での極限の葉の条件

`hFrameV3_iff_parts`（`V3AFrSplit.lean`）: `HFrameV3 ↔ HFrameQN ∧ HFrameLeaf ∧ HFrameUnused`。右辺が 3 つの子である。

Lean: `HFrameV3`, `FrameV3` (`WfExQ2.lean`), `TP1LeafG`, `TP1WLeafG` (`V3TP1CutG.lean`),
`hFrameV3_of_parts`, `hFrameV3_iff_parts`, `hFrameV3_of_pfx` (`V3AFrSplit.lean`)

## ツリー

- 🚨 [frame-qn](frame-qn/README-ja.md) — 枠 `t = 1`・`q ≠ r` の 3 欄が、すべての標準形で成り立つ（`HFrameQN`）
- 🚨 [frame-leaf](frame-leaf/README-ja.md) — 切り口の極限の葉が、すべての標準形で `s < fsD(k, η)` を満たす（`HFrameLeaf`）
- 🚨 [frame-unused](frame-unused/README-ja.md) — どの定理も読まない 6 欄（`HFrameUnused`）。証明するのでなく `Inv3V3` から外す

## ポイント

- **どの欄が読まれているか。** 最上位の 2 定理について Lean で測った（このディレクトリの `draft_deps.lean`・
  `draft_deps2.lean`、どちらも緑。`translation_order_res30` と `translation_surj_res39` から 13,841 個の定数に届く）:
  - `Inv3V3.adsx`・`Inv3V3.aus`・`Inv3V3.tplosx`・`Inv3V3.tp1` を読む定理は 1 つだけで、
    `V3Main.qn_carrierV3`（展開の歩 `t = 1`・`q ≠ r`）である。これが `WfQnA18.t1_main_vlocSX3` に渡す。
  - `Inv3V3.tploq`・`Inv3V3.auw0`・`Inv3V3.trigs`・`Inv3V3.tplon`・`Inv3V3.adn0`・`Inv3V3.tp1w` は、届く定理の
    どれも読まない。`Inv3V3.casesOn`・`Inv3V3.rec`・`Inv3V3.recOn` には届かず、届く定理の中に `Inv3V3`・`FrameV3` からの
    原始的な射影もない。`q = r` のエンジン（`qr_carrierV3`・`qr_carrier_stepV3`）は、これらの欄を `M[n]` の
    不変条件へ渡すだけである。
  - `FrameV3.mk` を使う定理はない。`FrameV3` は `HFrameV3` か `FrameAtN` から取り出すだけである。
- **読まれる欄が使われる場所**（`WfQnA18.t1_main_vlocSX3` のソースを読んだ）: 展開する行列 `M` の、最後の列の枠。
  `TP1C` は `WfQnH3.hW_of_TP1_0` を通してだけ使われ、その枠は `i < x`、`c` は数える子、`i` と `c` がともに `D`
  （`DepX M x true`）に入る `(i, c)` である。`AbsDSX` は `hADζX_of_absDSX`、`AbsUS` は `hAUζ_of_absUS`、`TPLoSX` は
  `tplB_of_tpLoSX` を通す。
- **`HFrameV3` を適用する場所**（grep）: `last_inv`（`N = M.take x`、最後の列を除いた付値）、`expOutV3_of_core` と
  `t2_carrierV3U`（`N = M[n]`）、`WfExQ3.frameAtN_of_glob`（`N = M[n]`、`t = 1`、すべての付値）。これらの場所では、
  欄を `Inv3V3 N` に入れるだけである。
- **ここから出る道**（実行していない。既存のファイルの編集が要る）。
  1. 読まれない 6 欄を `Inv3V3` から、枠の 5 欄を `FrameV3` から、`TP1WLeafG` を `HFrameV3` と `FrameAtN` から外す。
     これで `frame-unused` は消える。
  2. 読まれる 4 欄は、歩 `t = 1`・`q ≠ r` の `M` での入力としてだけ要る。そこでは `StepCtx3 M ρ rk` が使える。
     すべての標準形 `N` で求めるのをやめ、そこで（`HQNInputsV3`、補題 `t1-qn-inputs` の欄として）求めれば、
     `M` とその接頭辞の `Inv3V3`、最後の列を除く関係を循環なしに使える。今の形ではこれができない:
     `inv3V3_res30` は `HFrameV3` から証明されているので、`HFrameV3` の証明は `Std N`・`Cons`・`Rk`・`Good3` しか使えない。
- **今の形の欄ごとの測定**（`probe_fields.py`。Lean の形は `tmp/wf/WfExQ/audit3.py`・`tools/probe_frame7.py`・
  `tools/probe_trigs0.py`・`tools/probe_leafg.py` のもの）。上限つきの測定: 100 MB 未満の 79 集合のそれぞれから
  無作為に 6,000 個、SRO 未満の 352,923 個（`cap6000.json`）。例外はどの欄も 0。実例の数:

  | 欄 | 実例 | 実例のある行列 |
  |---|---|---|
  | `adsx` | 212,833（うち 3,360 は悪い形の選言肢で成り立つ） | 62,765 |
  | `aus` | 39,954 | 20,665 |
  | `tplosx` | 458,103（うち 6,720 は悪い形の選言肢で成り立つ） | 80,612 |
  | `TP1LeafG` | 250 | 189 |
  | `TP1WLeafG` の極限の葉 | 212 | 160 |
  | `TP1WLeafG` の後続の葉 | 0 | 0 |
  | `tploq` | 386,042 | 20,220 |
  | `auw0` | 1,121 | 568 |
  | `trigs` | 5,254 | 5,254 |
  | `tplon` | 22,574 | 5,853 |
  | `adn0` | 11,596 | 3,234 |

  測った行列のうち 130,016 個が枠 `t = 1`・`q ≠ r` を持つ。
- 以前の測定 `tools/probe_hframe.py`・`tools/probe_frame7.py`・`tools/probe_leafg.py` は、以前の形 `HFrameV2`・
  `HLeafV2` のためのものである。
- ここにあるファイル: `probe_fields.py`（測定。`LIVEONLY=1` で読まれる欄だけ測る）、`dump.py`（1 つの行列の値・`D`・
  始点・実例を印字する）、`draft_deps.lean`・`draft_deps2.lean`（欄の使われ方）、`cap6000.json`・`cap_cls.json`・
  `full_small_live.json`（結果）、`sets_small.txt`（79 集合）。
- **どの欄が「`N` が標準形であること」を要するか**（`probe_struct.py`・`probe_nonstd.py`: SRO 未満の非標準形で、
  `SInv`・`SInvX` の構造の欄をすべて満たす行列の上で欄を測る。「運ばれる欄」は `Inv3V3` の値の欄 `cons`・`good`・`rank`・
  `vs`・`fc`・`fo`・`kd`・`td`・`ph`・`fc3`・`vra`・`rootS`・`rootP` で、`tmp/wf/WfInvX/audit.py` で確かめる）:
  - `adsx`・`aus`・`tplosx`: 試した非標準形のすべてで例外 0。運ばれる欄や `Good3` が破れている行列でも成り立つ。
    8 列までの、構造の欄を満たす非標準形 795,960 個の全部（`struct8.json`。実例は 2,841・34・8,262）と、40 列までの
    標準形の変異（`nonstd_t1.json`・`nonstd_bad.json`・`nonstd_leaf.json`。非標準形 27,835 個。実例は 8,156・163・
    26,944）。だからこの 3 欄が `N` の履歴を要するという証拠はない。
  - `TP1LeafG` は `N` 自身が標準形であることを要する。次の 21 列の行列で偽である:
    `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(4,2,0)(5,3,1)(6,3,1)(7,3,0)(5,3,1)(6,3,1)(7,1,0)`。
    これは標準形でなく、構造の欄と運ばれる欄をすべて満たし、真の接頭辞はすべて標準形である（`i = 8`、`c = 12`、
    `s = ω^2`、`k = Ω_1`、`fsD(k, η) = ω`）。`frame-leaf` を見よ。
  - 読まれない欄のうち `tploq`・`tplon`・`adn0` は非標準形で例外 0。`trigs` と `TP1WLeafG` の両方の部分は非標準形で
    破れる（`trigs` は、`struct8.json` では `Good3` が破れているところだけ）。
- **始点。** `q ≠ r` のとき、始点 `o_{N.take x}(r)` は `E_μ = ψ_μ(Ω_{μ+1})` 以上である: 130,016 個の枠の全部
  （`cap6000_live.json`）。帰納法の歩では証明済み: `seedGeE_of_ctx`（`V3AFrStep.lean`、`seed_arg_ge` から）。3 欄の
  始点を `E_μ` に替えた形は、標準形で**偽**である。`frame-qn` を見よ。
- `V3AFrStep.lean`: `qn_carrierV3_of_inputs` は、読まれる 4 つの事実（`QNFrameInputs`: `M` の `TP1C`・`TPLoSX`・
  `AbsDSX`・`AbsUS`）を明示の仮定にした `qn_carrierV3` で、不変条件の枠の欄を読まない。上の道のあとで歩が取る形である。
- `V3AFrTP1S.lean`: `t1_main_vlocSX3S`・`qn_carrierV3_of_inputsS`。歩 `t = 1`・`q ≠ r` が要するのは、始点での、`D` の
  枠だけでの `TP1`（`TP1S`）であって、添字 `ψ_μ(1)` での `TP1C` ではない。だから上の道のあとでは、歩の入力は
  `QNFrameInputsS` = `TP1S`・`TPLoSX`・`AbsDSX`・`AbsUS` になる。これは同じ種類の 4 つの主張である（「`M` の評価が行う
  比較は、穴 `Ω_{μ+1}` を始点に替えても結果が変わらない」）。`N` の履歴を要すると分かっている唯一の部分 `TP1LeafG` は、
  その中にない。
