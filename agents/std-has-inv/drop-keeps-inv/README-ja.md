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

`hDropInputsV3_of_parts` は `HDropInputsV3` を 4 つの残りから証明する。残りは `hard`・`ws`・`ab`・`ua` に 1 つずつある（未証明の子）。4 つの残りは `HDropInputsV3` から出る（`parts_of_hDropInputsV3`）。どれも、置き換えた入力より強くない。証明済みのこと:

- `vst` は証明済み（残りなし）。
- `hard` は、ある区間の成分のうち 4 つの項の補題で済まないものについての主張に帰着した。標本では、どの事例にもそのような成分がない（`hard-gap`）。この残りの 2 つ目の形は、新しい状態の 2 つの場所にある、新しい状態より大きい成分の上界である（`HHardTail`、`hDropInputsV3_of_tail`）。標本では、そこに新しい状態より大きい成分はない。
- `ws`: 後半（`WeakCS2`）は最後の列を除く補題の結論から出て、2 種類の列で、`ε_0` 以上でだけ要る。前半は弱い源 `k = x − 1` について証明済み（`bump-weak-src`）。
- `ua`: 標準の最後の項だけが要る。bump の項または `v(P_1(x − 1))` が `ε_0` 未満の場合と、`v(P_1(x − 1))` が `v(P_0(x − 1))` の接頭辞の場合は証明済み（`upg-abs`）。
- `ab` は、`x` を bump の子に持ち、それより前の bump の項が変わらない列と、bump の項が `ε_0` 未満の場合で証明済み（`bump-abs`）。

Lean: `HDropInputsV3`, `DropInputsV3`, `dropV3_of_inputs`, `hDropV3_of_inputs` (`V3DropV3.lean`), `hDropInputsV3_of_parts`, `parts_of_hDropInputsV3`, `hDropInputsV3_of_I`, `HDropInputsI`, `drop_all_hardWIB` (`V3ADrDrop.lean`), `hDropInputsV3_of_tail` (`V3ADrTail.lean`), `HardArg` (`V3DropStrong.lean`), `VSmallNew` (`V3DropMain.lean`), `BumpWeakSrcB2` (`WfSdP2.lean`), `BumpAbsCB2` (`WfSdH4.lean`)

## ツリー

- ✅ [vst-from-drop](vst-from-drop/README-ja.md) — 入力 `vst`（`VSmallNew`）は、子での最後の列を除く補題の結論と `M` の `VSmallF` から出る
- 🚨 [hard-gap](hard-gap/README-ja.md) — 子の高い部分が下がる書き換えの枠で、新しい引数の成分のうち古い子より大きいものは、新しい状態以下（`HHardGap`）
- 🚨 [bump-weak-src](bump-weak-src/README-ja.md) — `x` が数える子のとき bump の子の下に深い弱い源はなく、弱く変わった `v′` は bump 型の列と上げの元で弱い成分の条件を満たす（`HBumpWeakSrc`）
- 🚨 [bump-abs](bump-abs/README-ja.md) — 変わる bump の項で、`ε_0` 以上かつ葉の bump の子が消える場合を除いて、`v(P_1 i)` の加数は `◁` で吸収される、または弱い道が成り立つ（`HBumpAbs`）
- 🚨 [upg-abs](upg-abs/README-ja.md) — `x − 1` の上げが消えるところで、`ε_0` 以上では、`v(P_1(x − 1))` の加数は `◁` で吸収される、または弱い条件が成り立つ（`HUpgAbsC`）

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
- うまくいった方法（2026-11-15）。最後の列を除く補題は、`M.take x` の呼び出しの順位についての帰納法である。入力は 1 つの呼び出しで使い、そこでは順位の小さい呼び出しすべての結論（`PO`・`PV2`）が分かっている。だから入力は、これらを前提に加えた帰納的な形に置き換えられる。これらから出る入力は入力でなくなる。`V3ADrDrop.lean` に、帰納法の定理の写しをこの変更つきで置いた: `po_of_hardI`・`pv_of_hardWI`・`drop_all_hardWI`（元は `WfDrE1.lean` の `po_of_hard2`・`pv_of_hardW2`・`drop_all_hardW2`）と、bump の枠 `g_levelBI`・`bump_relBI`・`bump_dropBI`（元は `WfSdP2.lean` の `g_levelB2`・`bump_relB2`・`bump_dropB2`）。帰納法のあとで、元の欄を結論から取り戻す（`vsmallNew_of_drop`・`hardArg_of_I`・`weakCS2_of_drop`・`shapeSrcB_of_I`）。これで型は `HDropInputsV3` と正確に一致する。
- 狭める限界。型 `DropInputsV3` を正確に作らなければならないので、欄を狭められるのは、狭い形と最後の列を除く補題の結論から元の欄が出るときだけである。`vst`・`hard`・`ws` の両方の部分ではこれができる（`PV2` の弱い場合が `WCSP2` と `CntX` を含む）。`ab` と `ua` のうち帰納法が使わない部分ではできない。`v′(i) ⊴ v(i)` のとき結論は吸収について何も言わず、`ab` は帰納法が使わないガードも含む。これらの部分を外すには型 `DropInputsV3` を変える必要がある（オーケストレーターの判断）。帰納法そのものが要るのは、`ab` は `σ′ = ρ′`・`i < x`・`StrongG` の場合だけ、`ua` の弱い側は吸収が成り立たない場合だけである。`ab`・`ua` のうち直接証明できた場合は残りから外せる（`ab` の、葉の bump の子が消える場合で行った）。
- 項の補題 `comps_small_of_lhd`（`V3ADrDrop.lean`）: `v′ ◁ v` で `v′` が標準形、`v` の段 `a` の成分がすべて `Ω_v` 以下または `B` 以下なら、`v′` の段 `a` の成分はすべて `Ω_{v′}` 以下または `B` 以下。証明は悪い成分の大きさについての降下で、`◁` の定義の `c` に悪い成分の先頭の添字を選ぶ。同じ降下で、`c` に悪い成分そのものを選ぶと `hard_descent` が出る。
- 元の形での実測（欄ごと。`probe_inputs.py`。100 MB 未満の 79 集合のそれぞれから最大 3,000 個の無作為な標本、195,821 行列。ログ `log_inputs_cap3000.txt`）: `hard` 348,634 件、`vst` 500,824 件、`ws` の形 6,571 件、`ws` の成分の条件 56,497 件、`ab` 5,085 件、`ua` 106,944 件。どの欄も例外 0。100 MB を超える 7 集合では、それぞれ最大 1,500 行列（10,500 行列。ログ `log_inputs_big_cap1500.txt`）: `hard` 22,616 件、`vst` 15,534 件、`ws` の形 12 件、`ws` の成分の条件 1,296 件、`ab` 965 件、`ua` 1,232 件。例外 0。4 つの残りは元の入力から Lean で出る（`parts_of_hDropInputsV3`）ので、元の入力の以前の測定がそのまま当てはまる。
- 以前に見つかった偽の形: 上げでの強い吸収（`UpgAbsX`）、形 `HDropU`（特別な族 `Bad2` を展開した行列で破れる）。今の入力は弱めた条件（`WCS2`・`BumpAbsCB2`）を使う。
- このディレクトリの測定: `probe_inputs.py`（元の形の 5 つの入力）、`probe_ws.py`・`probe_wcu.py`（今の形の `ws` の残り）、`probe_gap3.py`・`probe_gap4.py`・`probe_gap5.py`・`probe_gap6.py`・`probe_gap7.py`（今の形の `hard` の残り）、`probe_small.py`・`probe_uae.py`・`probe_ab.py`（`ua`・`ab` の残りの分類）、`probe_vst.py`・`probe_hard.py`・`probe_gap.py`・`probe_gap2.py`・`probe_ua.py`（事例の分類）、`probe_oldup.py`・`probe_vsanc.py`・`probe_ancdom.py`（古い値についての主張）、`bf_hard.py`（`hard` の項の形の総当たり）、`check_cex2.py`・`check_cex3.py`・`check_cex4.py`（`hard` の項の形の反例）、`show_hard.py`・`show_hard2.py`・`show_gap.py`・`show_ua.py`（事例を項つきで表示）。`run_bg.sh` はバックグラウンドの実行を始めて pid を書く。`run_big.sh` は同じことを 100 MB を超える集合のためのロックの下で行う。`fill_ws.py`・`fill_ab.py`・`fill_small.py` は測定の数を子の README に書く。以前の形のための測定: `tools/probe_dropres.py`。
- 順序保存の核心（`expand-t2-keeps-inv/t2-seed-frames/qr-no-switch` を見る）も、最後の葉の変化が最後の列を除いたときにどう伝わるかについての主張である。
