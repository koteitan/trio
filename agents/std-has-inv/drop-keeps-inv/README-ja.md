[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# drop-keeps-inv

最後の列を除く補題の入力が、すべての標準形の最後の列で成り立つ（`HDropInputsV3`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

`Inv3V3 M ρ rk` を満たす標準形 `M`（`≠ SRO`、長さ `≥ 2`）について、最後の列 `x` を除く補題の 5 つの入力が成り立つ（`DropInputsV3 M ρ rk`）。ここで `ρ′ = drop1 M x rk` は `M.take x` の標準の付値、`o′`・`v′` はその値である。

- `hard`（`HardArg`）: `M.take x` の枠で、最後の数える子が同じ添字 `s > v(i)` で `⊴` の関係にあり、古い子と新しい子がともに状態を書き換え、高い部分が違うとき、新しい引数の段 `v(i)` の成分は `H s y′` 以下
- `vst`（`VSmallNew`）: `v` が変わる `M.take x` の最後の数える子について同じこと
- `ws`（`BumpWeakSrcB2`）と `ab`（`BumpAbsCB2`）: bump の項での強い吸収、または弱い道
- `ua`: `x − 1` が `k` へ上げ、`v(k) = v(P_1(x − 1)) + W`、`W ≠ 0` のとき、`v(P_1(x − 1))` の加数 `q < W` はすべて `q ◁ W`、または弱い条件 `WCSP2` が成り立つ

`hDropInputsV3_of_parts` は `HDropInputsV3` を 4 つの残りから証明する。残りは `hard`・`ws`・`ab`・`ua` に 1 つずつある（未証明の子）。入力 `vst` は証明済み。4 つの残りは `HDropInputsV3` から出る（`parts_of_hDropInputsV3`）。どれも、置き換えた入力より強くない。

Lean: `HDropInputsV3`, `DropInputsV3`, `dropV3_of_inputs`, `hDropV3_of_inputs` (`V3DropV3.lean`), `hDropInputsV3_of_parts`, `parts_of_hDropInputsV3`, `hDropInputsV3_of_I`, `HDropInputsI`, `drop_all_hardWIB` (`V3ADrDrop.lean`), `HardArg` (`V3DropStrong.lean`), `VSmallNew` (`V3DropMain.lean`), `BumpWeakSrcB2` (`WfSdP2.lean`), `BumpAbsCB2` (`WfSdH4.lean`)

## ツリー

- ✅ [vst-from-drop](vst-from-drop/README-ja.md) — 入力 `vst`（`VSmallNew`）は、子での最後の列を除く補題の結論と `M` の `VSmallF` から出る
- 🚨 [hard-gap](hard-gap/README-ja.md) — 子の高い部分が下がる書き換えの枠で、新しい引数の成分のうち古い子より大きいものは、新しい状態以下（`HHardGap`）
- 🚨 [bump-weak-src](bump-weak-src/README-ja.md) — bump の子の下の弱い源は悪い形を持ち、弱く変わった `v′` は弱い成分の条件を満たす（`HBumpWeakSrc`）
- 🚨 [bump-abs](bump-abs/README-ja.md) — 変わる bump の項で、`v(P_1 i)` の加数は `◁` で吸収される、または弱い道が成り立つ（`HBumpAbs`）
- 🚨 [upg-abs](upg-abs/README-ja.md) — `x − 1` の上げが消えるところで、`v(P_1(x − 1))` の加数は `◁` で吸収される、または弱い条件が成り立つ（`HUpgAbsC`）

## ポイント

- 最後の列を除く補題そのものは証明済み（`drop_all_hardW2B`）。入力から `DropV3 M ρ rk`（`M.take x` の値と `M` の値の関係）が出る。未証明なのは入力である。
- 結論 `HDropV3` は多くの場所で使う: `prefix_inv`、文脈 `ctx3`、全射の側の下界（`hEngPath_of`・`hCntAtG0_of`）。
- 各入力を使う場所（`WfDrE1.lean`・`WfSdP2.lean` を読んだ。2026-11-15）:
  - `hard`: 1 か所。`o` の段 `po_of_hard2` で、`node_ot_hard`（`V3DropStrong.lean`）を通して使う。「両方が書き換える、添字が同じ、`v(i) < s`、高い部分が違う」場合に `o′(i) = ψ_{v(i)}(H s y′)` が標準形であることを与える。
  - `vst`: `po_of_hard2`（新しい最後の子の添字の成分）で使い、結論 `DropV3` にも渡す（`drop_presD2` が接頭辞の `VSmallF` に使う）。
  - `ws` の前半（`BumpWeakShapeSrcB`）: `bump_relB2` の弱い場合で、`x` が `i` の数える子のとき。`CntX` の 3 番目の場合を与える。
  - `ws` の後半（`WeakCS2`）: `bump_relB2` の弱い場合（bump 型の `i` での `v′(i)` の成分の条件）と、`pv_of_hardW2` で `i + 1 < x` の列 `i` が `k` へ上げ、`v(k)` が弱く変わるとき。
  - `ab`: `bump_relB2` の強い場合（`StrongG`）で、bump の項が `ε_0` 未満でないとき。
  - `ua`: `pv_of_hardW2` の `i = x − 1` で、`x − 1` の上げが消え、吸収が成り立たないとき。
- `ρ′` については前もって何も分からない。`M.take x` の不変条件は最後の列を除く補題から出す（`prefix_inv`）。入力を証明するときに使えるのは、`Inv3V3 M ρ rk`、構造 `SInv M`、`Cons (M.take x) ρ′`、`chg_off`（`ChgX` の外では値が同じ）、`chg_struct` である。
- うまくいった方法（2026-11-15）。最後の列を除く補題は、`M.take x` の呼び出しの順位についての帰納法である。入力は 1 つの呼び出しで使い、そこでは順位の小さい呼び出しすべての結論（`PO`・`PV2`）が分かっている。だから入力は、これらを前提に加えた帰納的な形に置き換えられる。これらから出る入力は入力でなくなる。`V3ADrDrop.lean` に、帰納法の 3 つの定理の写し（`po_of_hardI`・`pv_of_hardWI`・`drop_all_hardWI`。元は `WfDrE1.lean` の `po_of_hard2`・`pv_of_hardW2`・`drop_all_hardW2`）をこの変更つきで置いた。`VSmallNew` は仮定でなくなり、`HardArg` は `HardArgI` になった。帰納法のあとで、`VSmallNew` と `HardArg` そのものを結論から取り戻す（`vsmallNew_of_drop`・`hardArg_of_I`）。これで型は `HDropInputsV3` と正確に一致する。
- していないこと: `ws` と `ab` の同じ変更。これらは bump の枠（`WfSdP2.lean` の `g_levelB2`・`bump_relB2`・`bump_dropB2`、約 450 行）で使い、そこは元のまま使っている。そこでは bump の子の下の孫での結論が手元にある（`hIH`）。この 3 つの定理の写しを作れば帰納的な形になる。
- 項の補題 `comps_small_of_lhd`（`V3ADrDrop.lean`）: `v′ ◁ v` で `v′` が標準形、`v` の段 `a` の成分がすべて `Ω_v` 以下または `B` 以下なら、`v′` の段 `a` の成分はすべて `Ω_{v′}` 以下または `B` 以下。証明は悪い成分の大きさについての降下で、`◁` の定義の `c` に悪い成分の先頭の添字を選ぶ。同じ降下で、`c` に悪い成分そのものを選ぶと `hard_descent` が出る。
- 今の形での実測（欄ごと。`probe_inputs.py`。各集合から最大 3,000 個の無作為な標本、一覧の最初の 20 集合、49,213 行列）: `hard` 97,387 件、`vst` 127,007 件、`ws` の形 1,691 件、`ws` の成分の条件 16,090 件、`ab` 2,426 件、`ua` 23,004 件。どの欄も例外 0。ログ: `log_inputs_cap3000_first20.txt`。100 MB 未満のすべての集合での実行は `log_inputs_cap3000.txt`。
- 以前に見つかった偽の形: 上げでの強い吸収（`UpgAbsX`）、形 `HDropU`（特別な族 `Bad2` を展開した行列で破れる）。今の入力は弱めた条件（`WCS2`・`BumpAbsCB2`）を使う。
- このディレクトリの測定: `probe_inputs.py`（今の形の 5 つの入力）、`probe_vst.py`・`probe_hard.py`・`probe_gap.py`・`probe_ua.py`（事例の分類）、`bf_hard.py`（`hard` の項の形の総当たり）、`show_hard.py`・`show_hard2.py`・`show_ua.py`（事例を項つきで表示）。`run_bg.sh` はバックグラウンドの実行を始めて pid を書く。以前の形のための測定: `tools/probe_dropres.py`。
- 順序保存の核心（`expand-t2-keeps-inv/t2-seed-frames/qr-no-switch` を見る）も、最後の葉の変化が最後の列を除いたときにどう伝わるかについての主張である。
