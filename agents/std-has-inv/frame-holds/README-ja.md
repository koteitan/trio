[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# frame-holds

段 `t = 1`、`q ≠ r` の枠の事実は、不変条件を持つすべての標準形で成り立つ（`HFrameV3`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

2026-11-17 から（codex の作業 11。`refactor.md`）: すべての標準形 `M`（`≠ SRO`、`≠ []`）と、`Inv3V3 M ρ rk` を満たし、すべての接頭辞 `M.take j` がその落とした付値で `Inv3V3` を満たす `ρ`、`rk` について: `QNFrameInputsL M ρ rk`。つまり `M` の最後の列 `x`（行 1 が 0 でなく行 2 が 0、`r = P_1(x)`、`P_0(x) ≠ r`）での `TP1LeafS`、`TPLoSX`、`AbsDSX`、`AbsUS`。使う側はただ 1 つ `qn_carrierV3`（段 `t = 1`、`q ≠ r`）で、`qn_carrierV3_of_inputsL` を通る。

その日より前の `HFrameV3` は、すべての標準形で最後の列の枠の 8 欄（`FrameV3`）と葉の条件 `TP1LeafG`・`TP1WLeafG` を求め、`Inv3V3` は枠の欄を 10 個運んでいた: `adsx`・`aus`・`tp1`・`tplosx`（`qn_carrierV3` だけが読む）と、`tp1w`・`tploq`・`auw0`・`trigs`・`tplon`・`adn0`（どの宣言も読まない）。これらを外した。`Inv3V3` の欄は 13 個。

Lean: `HFrameV3`（`WfExQ2.lean`、名前空間 `Ytosk.WfExQ2`）、`QNFrameInputsL`、`TP1LeafS`（`WfExQ2.lean`、名前空間 `Ytosk.AFr`）、`qn_carrierV3`（`V3QNCarrierV3.lean`）、`qn_carrierV3_of_inputsL`（`V3AFrTP1L.lean`）

## ツリー

- 🚨 [frame-qn](frame-qn/README-ja.md) — 枠 `t = 1`・`q ≠ r` の 3 欄が、すべての標準形で成り立つ（`HFrameQN`）
- 🚨 [frame-leaf](frame-leaf/README-ja.md) — 切り口の極限の葉が、すべての標準形で `s < fsD(k, η)` を満たす（`HFrameLeaf`）

## ポイント

- 兄弟を複製した族で（2026-11-20。`agents/std-has-inv/make_sibdup_family.py`、標準形 196,645 個。`probe_fields.py` に `LIVEONLY=1`、ログ `fields_sibdup.log`）: 使われる欄は失敗 0。失敗するのは偽と分かっている制限のない形 `holedom` だけ（7 回。`std_b` では 80 回）。
- 長い行列で（2026-12-11。3 つの `gen_beam` 集合の 15〜20 列の標準形 3,937,916 個を 17 分割。`LIVEONLY=1` の `probe_fields.py`、ログ `fields_beam_long.log`）: 生きている欄は失敗 0（`adsx` 61,616 件、`aus` 3,228 件、`leaf` 3 件、`tp1D` 1,797,851 件）。失敗するのは制限のない形 `holedom` だけ（44,503 件中 2,560 件）。
- 2026-11-17: 前の子 `frame-unused`（どの宣言も読まない 6 欄）は、欄そのものと一緒に消した。README は git の履歴にある。子は `QNFrameInputsL` の部分になった: `frame-qn`（`TPLoSX`・`AbsDSX`・`AbsUS`）と `frame-leaf`（`TP1LeafS`）。下のポイントは前の `HFrameV3` についてのもの。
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
  `AbsDSX` は `hADζX_of_absDSX`、`AbsUS` は `hAUζ_of_absUS`、`TPLoSX` は `tplB_of_tpLoSX` を通す。`TP1C` は
  `WfQnH3.hW_of_TP1_0` を通して 1 回だけ使われる: 枠 `(i, c)`（`i < x`、`c` は数える子、`i` と `c` がともに `D`
  （`DepX M x true`）に入る）で、添字についての単調性から、すべての `m` について `B < fsD(y, gamS μ b_r seed m)` を得る。
- **`HFrameV3` を適用する場所**（grep）: `last_inv`（`N = M.take x`、最後の列を除いた付値）、`expOutV3_of_core` と
  `t2_carrierV3U`（`N = M[n]`）、`WfExQ3.frameAtN_of_glob`（`N = M[n]`、`t = 1`、すべての付値）。これらの場所では、
  欄を `Inv3V3 N` に入れるだけである。
- **歩が要するのは、欄より少ない**（Lean、緑。どの定理も、元の証明の仮定を 1 つ取り替えたものである）:
  - `qn_carrierV3_of_inputs`（`V3AFrStep.lean`）: `M` の `TP1C`・`TPLoSX`・`AbsDSX`・`AbsUS` を明示の仮定
    （`QNFrameInputs`）にした `qn_carrierV3`。不変条件の枠の欄を読まない。
  - `t1_main_vlocSX3S`・`qn_carrierV3_of_inputsS`（`V3AFrTP1S.lean`）: `TP1C` を `TP1S` に替えた。`TP1S` は、`D` の枠
    だけでの比較 `B < fsD(y, seed)` である。
  - `t1_main_vlocSX3L`・`qn_carrierV3_of_inputsL`（`V3AFrTP1L.lean`）: `TP1S` を、`PH3cG`（`Inv3V3` の運ばれる欄）と
    `TP1LeafS` に替えた。`TP1LeafS` は、`D` の枠での、始点での切り口の極限の葉 `s < fsD(k, seed)` である。入力は
    `QNFrameInputsL` = `TP1LeafS`・`TPLoSX`・`AbsDSX`・`AbsUS` になる。同じ種類の 4 つの主張である:
    「`M` の評価が行う比較は、穴 `Ω_{μ+1}` を始点に替えても結果が変わらない」。
  - `tp1LeafS_of_pfx_ctx`（`V3AFrMain.lean`）: 歩では、形の主張 `TP1LeafPfx` から `TP1LeafS` が出る。
  - `absUS_hole_of_dom`・`absDSX_hole_of_dom`（`V3AFrHole.lean`）: 歩では、吸収する項が穴 `Ω_{μ+1}` である呼び出しでの
    `AbsUS`・`AbsDSX` が、成分の支配（`HoleDomU`・`HoleDomB`。測ってあるが証明していない。`frame-qn` を見よ）から出る。
- **どの主張が「`N` が標準形であること」を要するか**（`probe_struct.py`・`probe_nonstd.py`・`probe_lastcol.py`: SRO 未満の
  非標準形で、`SInv`・`SInvX` の構造の欄をすべて満たす行列。「運ばれる欄」は `Inv3V3` の値の欄 `cons`・`good`・`rank`・
  `vs`・`fc`・`fo`・`kd`・`td`・`ph`・`fc3`・`vra`・`rootS`・`rootP` で、`tmp/wf/WfInvX/audit.py` で確かめる）。非標準形は 4 つの
  探索から取った: 8 列までの、構造の欄を満たすもの 795,960 個の全部（`struct8.json`）。45 列までの標準形の変異 31,632 個
  （`nonstd_t1.json`・`nonstd_bad2.json`・`nonstd_leaf2.json`・`nonstd_aus.json`）で、うち運ばれる欄をすべて満たすものが
  1,881 個。標準形 `S` に、構造の欄を保つ任意の列 `x` を足した `S ++ [x]` 32,615 個（`lastcol.json`、種は 24 集合から）で、
  うち運ばれる欄をすべて満たすものが 1,778 個。2 番目の探索で見つかった、運ばれる欄をすべて満たす非標準形のうち 200 個の
  変異 22,257 個（`gen2.json`）で、うち運ばれる欄をすべて満たすものが 12,074 個。
  - `TP1LeafG`（と `TP1C`）は `N` 自身が標準形であることを要する。`TP1WLeafG` の 2 つの部分も同じで、どちらも、運ばれる
    欄をすべて満たすある非標準形で破れる（`nonstd_leaf2.json`）。`TP1LeafG` は次の 21 列の行列 `N₁` で偽である:
    `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(4,2,0)(5,3,1)(6,3,1)(7,3,0)(5,3,1)(6,3,1)(7,1,0)`。
    これは標準形でなく、構造の欄と運ばれる欄をすべて満たし、真の接頭辞はすべて標準形である（`i = 8`、`c = 12`、
    `s = ω^2`、`k = Ω_1`、`fsD(k, η) = ω`）。`N₁` で、始点での形 `TP1S` と `TP1LeafS` は成り立つ。`frame-leaf` を見よ。
  - `adsx`・`aus`・`tplosx` は `N` の運ばれる欄を要する。それ以上を要するという証拠はない。`AbsDSX` と `TPLoSX` は、
    手で作った次の 11 列の行列 `N₂` で偽である: `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,1,0)(2,1,0)(3,2,1)(4,2,1)(5,1,0)`。
    これは標準形でなく、構造の欄と `cons`・`rank`・`good` を満たし、`vs`・`fc3`・`vra` が破れている
    （`v(1) = ψ_0(Ω_{Ω_1})` が始点 `ψ_0(Ω_{v(1) + ω^2})` より大きい。`AbsDSX` は `i = 8`、`TPLoSX` は `c = 1` と
    `c = 7`）。運ばれる欄をすべて満たす非標準形の上では例外がない（変異: 実例 1,397・524・3,145。`S ++ [x]`: 281・34・
    884。2 世代目: 13,222・5,852・24,559）。探索では、それ以外の非標準形でも例外は見つからなかった（実例: 8 列まで
    2,841・34・8,262。変異 25,701・10,666・48,965。`S ++ [x]` 27,797・4,606・70,387。2 世代目 27,842・11,631・53,307）:
    破れるには `N₂` のような形が要り、探索はそこに届かなかった。
  - `TP1S`・`TP1LeafS`（使用側が要する、始点での形）も運ばれる欄を要する。`TP1S` は次の 12 列の行列 `N₃` で偽である:
    `(0,0,0)(1,1,1)(2,1,0)(3,2,1)(4,1,0)(5,2,1)(6,0,0)(6,0,0)(5,2,0)(3,1,0)(4,2,1)(5,2,0)`
    （`i = 2`、`c = 9`）。標準形でなく、11 列の接頭辞は標準形で、運ばれる欄のうち破れているのは `ph` だけである。
    運ばれる欄をすべて満たす非標準形の上では例外がない（変異: `TP1S` は実例 1,655、`TP1LeafS` は 206。`S ++ [x]`:
    `TP1S` は 2,059。2 世代目: `TP1S` は 18,180、`TP1LeafS` は 1,219）。同じ行列の上で `TP1LeafG` は 45 回破れる。`TP1LeafS` は `Good3` を満たす非標準形の上で例外がなく
    （実例 565）、`Good3` がなければ破れる（852 のうち 180）。
  - だから 4 つの入力 `TP1LeafS`・`TPLoSX`・`AbsDSX`・`AbsUS` は、履歴を使わず、行列自身の `Inv3V3`（運ばれる欄）から
    証明する候補である。`TP1LeafG` はそうでない。
  - 読まれない欄のうち `tploq`・`tplon`・`adn0` は非標準形で例外 0。`trigs` と `TP1WLeafG` の両方の部分は非標準形で
    破れる（`trigs` は、`struct8.json` では `Good3` が破れているところだけ）。
- **ここから出る道**（実行していない。既存のファイルの編集が要る。編集は [refactor-ja.md](refactor-ja.md) に宣言ごとに
  挙げた）。
  1. `Inv3V3` から 10 欄 `adsx`・`aus`・`tp1`・`tplosx`・`tp1w`・`tploq`・`auw0`・`trigs`・`tplon`・`adn0` を外す。
     すると `Inv3V3` を作るのに `FrameV3`・`FrameAtN`・`HFrameV3` と 2 つの葉の条件が要らなくなり（`inv3V3_of_parts` は
     `CarryV3` と、構造から出る欄だけを取る）、この補題は最上位の定理から消える。
  2. `qn_carrierV3` の代わりに `qn_carrierV3_of_inputsL` を使い、`QNFrameInputsL M ρ rk` を歩 `t = 1`・`q ≠ r` の入力
     （補題 `t1-qn-inputs`）に加える。そこでは `StepCtx3 M ρ rk` が使えるので、`M` とその接頭辞の `Inv3V3`、最後の列を
     除く関係を循環なしに使える。今の形ではこれができない: `inv3V3_res30` は `HFrameV3` から証明されているので、
     `HFrameV3` の証明は `Std N`・`Cons`・`Rk`・`Good3` しか使えない。
- **今の形の欄ごとの測定**（`probe_fields.py`。Lean の形は `tmp/wf/WfExQ/audit3.py`・`tools/probe_frame7.py`・
  `tools/probe_trigs0.py`・`tools/probe_leafg.py` のもの。`d3s` の 3,000 個の上で、`aus`・`adsx`・`tplosx` の実例の数は
  `tools/probe_inv2.py`・`audit3.py` と一致する）。例外はどの欄も 0。読まれる欄: `cap40000_live.json`、
  100 MB 未満の 79 集合のそれぞれから無作為に最大 40,000 個、SRO 未満の 1,415,678 個、そのうち枠 `t = 1`・`q ≠ r` を
  持つものが 528,081 個。読まれない欄: `cap6000.json`、同じ集合から 6,000 個ずつ、352,923 個。葉の組は `leaf_full_small.json` でも測った:
  79 集合の行列の全部（形の主張 `TP1LeafPfx` は 1,984 個の組で例外なし）。`leaf_big_cap300000.json` でも測った:
  100 MB を超える 7 集合の 1,974,273 個（組 250 個、例外なし、後続の葉なし）。100 MB を超える 7 集合のうち 2 つ、
  100,000 個ずつ（`big_cap100000_live.json`: `graftA3`・`graftQ3`）: `adsx` は実例 622,601、`aus` は 29,468、`tplosx` は
  764,485 で例外 0、葉の組はない。

  | 欄 | 実例 | 実例のある行列 |
  |---|---|---|
  | `adsx` | 851,756（うち 15,352 は悪い形の選言肢で成り立つ） | 229,901 |
  | `aus` | 139,923 | 68,949 |
  | `tplosx` | 1,703,429（うち 30,704 は悪い形の選言肢で成り立つ） | 310,427 |
  | `TP1LeafG` | 625（うち 377 は `t = 1`・`q ≠ r` の `D` の枠）。79 集合の 5,142,114 個の全部では 1,984 | 444。1,363 |
  | `t = 1`・`q ≠ r` の `D` の枠での `TP1C` | 3,024,564 | 503,494 |
  | `TP1WLeafG` の極限の葉 | 5,142,114 個の全部で 1,838 | 1,261 |
  | `TP1WLeafG` の後続の葉 | 5,142,114 個の全部で 0 | 0 |
  | `tploq` | 386,042 | 20,220 |
  | `auw0` | 1,121 | 568 |
  | `trigs` | 5,254 | 5,254 |
  | `tplon` | 22,574 | 5,853 |
  | `adn0` | 11,596 | 3,234 |

- **始点。** `q ≠ r` のとき、始点 `o_{N.take x}(r)` は `E_μ = ψ_μ(Ω_{μ+1})` 以上である: 528,081 個の枠の全部
  （`cap40000_live.json`）。帰納法の歩では証明済み: `seedGeE_of_ctx`（`V3AFrStep.lean`、`seed_arg_ge` から）。3 欄の
  始点を `E_μ` に替えた形は、標準形で**偽**である。`frame-qn` を見よ。
- 以前の測定 `tools/probe_hframe.py`・`tools/probe_frame7.py`・`tools/probe_leafg.py` は、以前の形 `HFrameV2`・
  `HLeafV2` のためのものである。
- ここにあるファイル: `probe_fields.py`（集合の行列の上の欄。`LIVEONLY=1` で読まれる欄だけ測る）、`probe_struct.py`
  （ある長さまでの、構造の欄を満たす行列の全部）、`probe_nonstd.py`（標準形の変異）、`probe_rand.py`（構造の欄を
  満たす無作為な行列。実例が少なく、主張には使っていない）、`dump.py`（1 つの行列の値・`D`・始点・実例）、
  `draft_deps.lean`・`draft_deps2.lean`（最上位の 2 定理での欄の使われ方）、`draft_deps3.lean` と `deps3.log`（ビルド全体で
  欄に触れる宣言）、`refactor.md`（編集）、結果の `*.json` とその記録、`sets_small.txt`（79 集合）、`sets_big.txt`・
  `run_big.sh`（100 MB を超える 7 集合）。
