[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# bump-weak-src

`x` が数える子のとき bump の子の下に深い弱い源はなく、弱く変わった `v′` は bump 型の列と上げの元で弱い成分の条件を満たす（`HBumpWeakSrc`）

状態: 🚨 未証明

## 補題

`M` を `Inv3V3 M ρ rk` を満たす標準形（`≠ SRO`、長さ `≥ 2`）、`x` をその最後の列、`ρ′` を `M.take x` の標準の付値とする。次の 3 つが成り立つ。

- 深い形（`BumpWeakShapeD`）。`i` は行 1・行 2 が 0 でなく、`j` は `i` の bump の子、`k` は `j` の子で `k + 1 < x`、`o(k) = ψ_w(y)`、`w ≠ 0` とする。`k` が弱い源で（`o′(k) ≠ o(k)`、`v′(k)` が `⊴ v(k)` でない）、`k` で `PV2` が成り立ち、`k` が `M` で数える子を持たないとする。`x` が `i` の数える子なら、`x − 1` の上げは吸収に失敗し（`UpgBad M ρ (x − 1)`）、行列は悪い位置を持つ（`BadPos M`）。
- bump 型の列での成分の条件（`WeakCSBump`）。`i < x` は行 1・行 2 が 0 でなく、`v(i)` は変わりうる呼び出しとする（`ChgX M x false i`）。`v′(i)` が標準形で、`ε_0` 未満でなく、`⊴ v(i)` でなければ `WCSP2 M ρ i (v′(i))`、すなわち `CS (v′(i))` または `WCS2 (v(P_0 i)) (v′(i))`。
- 上げの元での成分の条件（`WeakCSUpg`）。`i + 1 < x`、`i` の行 2 が 0、`i` が `k` へ上げるとする（このとき `v′(i) = v′(k)`、`v(i) = v(k)`）。`k` で `PV2` が成り立ち、`v′(k)` が `⊴ v(k)` でなく、`CS (v′(k))` が成り立たないなら、`WCSP2 M ρ i (v′(k))`。

`hDropInputsI_of_parts`・`shapeSrcB_of_I`・`weakCS2_of_drop` で、これから入力 `ws`（`BumpWeakSrcB2 = BumpWeakShapeSrcB ∧ WeakCS2`）が出る。

Lean: `HBumpWeakSrc`, `BumpWeakShapeD`, `BumpWeakShapeI`, `WeakCSBump`, `WeakCSUpg`, `shape_at`, `shapeI_of_D`, `upgBad_of_weak_last`, `shapeSrcB_of_I`, `weakCS2_of_drop`, `cs_of_lt_E0`, `bump_relBI` (`V3ADrDrop.lean`), `BumpWeakSrcB2` (`WfSdP2.lean`), `BumpWeakShapeSrcB` (`V3BumpDropB.lean`), `WeakCS2`, `WCSP2`, `WCS2` (`WfDrE1.lean`), `UpgBad`, `BadPos`, `CntX` (`V3DropMain.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 接いだ族で（2026-11-17。`agents/std-has-inv/probe_others_graft.py` を通した `../probe_wcu2.py`、`dropleaves_graft.log`）: `WeakCSUpg` の組 168 個は、どれも `v(P_0 i)` の成分でもある `v(P_0 k)` の成分以下（76 個は `v(P_0 k)` が `v(P_0 i)` の真の先頭部分）。ほかの類はない。落とす補題の入力 `vst`・`ws` はそこで失敗 0。
- 元の入力は 2 つの部分からなる。形（`BumpWeakShapeSrcB`）: `i` の bump の子 `j` の下の弱い源 `k`（`k < x` で `o′(k) ≠ o(k)`、`v′(k)` が `⊴ v(k)` でない。または `k = x` が `j` のただ 1 つの子で、`v′(i)` が `⊴ v(i)` でない）があり、`x` が `i` の数える子なら、`UpgBad M ρ (x − 1) ∧ BadPos M`。成分の条件（`WeakCS2`）: `v′(i)` が `⊴ v(i)` でないすべての `i < x` について `WCSP2 M ρ i (v′(i))`。
- 使う場所: 形は `bump_relBI`（bump 型の `i` での `v` の段の弱い場合で、`x` が `i` の数える子のとき。`CntX M ρ i` の 3 番目の場合を与える）。成分の条件は `bump_relBI`（弱い場合。結論 `PV2` の成分 `WCSP2 M ρ i (v′(i))` そのもの）と、`pv_of_hardWI` の上げの元。
- 成分の条件について証明済みのこと（`V3ADrDrop.lean`）:
  - `cs_of_lt_E0`: `ε_0` 未満の標準形の項は `CS` を満たす。だから bump 型の列では、`ε_0` 未満でない `v′(i)` だけが残る。
  - `weakCS2_of_drop`: `WeakCS2` は最後の列を除く補題の結論から出る。`PV2` の弱い場合が `WCSP2` を含むからである。だから残るのは、帰納法がこれを使う 2 か所だけである（`WeakCSBump`・`WeakCSUpg`）。
  - 上げの元 `i`（`k` へ上げる）では、`WCSP2 M ρ k (v′(k))` が `k` での `PV2` から分かっている。`CS (v′(k))` が成り立てば、`i` での条件が出る。残るのは `CS` がない場合で、`P_0(k)` を `P_0(i)` に替えた `WCS2` である。
  - 行 2 が 0 の `i = x − 1` での `WeakCS2` の事例は要らない。そこでは帰納法は `ua` を使い（`upg-abs` を見る）、その弱い側が同じ条件である。
- 形について証明済みのこと（`V3ADrDrop.lean`）:
  - `shape_at`: `k = x` の場合は「`x` は `i` の子」に反する。`k < x` では、`k` での `PV2`（帰納法の中で分かっている）から `CntX M ρ k` が出る。その 2 番目の場合は `col M j = bump M i` に反し、3 番目の場合は結論である。だから残るのは、数える子を持たない弱い源だけである（`BumpWeakShapeI`）。
  - `shapeI_of_D`・`upgBad_of_weak_last`: `k = x − 1` では結論が成り立つ。`x` は `x − 1` の子でないので、`v(x − 1)` が変わるのは上げが消えるときだけである。吸収が強ければ `v′(x − 1) ⊴ v(x − 1)`（`v_frame_xm1`）なので `UpgBad`。そして `x − 1` は `i` の bump の子 `j` の子で、これが `BadPos` である。
- 深い形の意味。`BadPos` は、`x − 1` の親が `x` の上にある列の bump の子であることを言う。紙の上では、`x` が `i` の子で `k + 1 < x` のとき、列 `x − 1` は `k` の真下にある（`j` の変わった子は `M.take x` での最後の子。`chg_only_last`）。だからその親は `x` の上にある列の子ではなく、`BadPos` は偽である。つまり深い形は、その前提の配置が起こらないことを言う。これは Lean にしていない。
- 今の形での実測（`probe_ws.py`。100 MB 未満の各集合から最大 3,000 個の無作為な標本。ログ `log_ws_cap3000.txt`）: 数はこの一覧の最後を見る。
- `WeakCSUpg` の事例の分類（`probe_wcu.py`。事例を含む 4 集合、それぞれ最大 3,000 行列。ログ `log_wcu_cap3000.txt`。166 件）: すべてで `k = i + 1`、`P_0(k) = P_1(i)`、`P_0(i) ≠ P_0(k)`、`v(P_0(k)) ≤ v(P_0(i))`。だから求められるのは、`v′(k)` の成分が押さえられることを、`v(P_1(i))` からより大きい `v(P_0(i))` へ移すことである。
- 元の入力の実測（`probe_inputs.py`。100 MB 未満の 79 集合のそれぞれから最大 3,000 個、195,821 行列、例外 0）: 形 6,571 件（すべて `x − 1` が祖先へ上げる場合）。成分の条件 56,497 件で、そのうち `i = x − 1` が 32,494 件、`CS` が成り立つのが 53,134 件。
- 以前に見つかった偽の形（`V3BumpDrop.lean`・`V3BumpDropB.lean` のコメント）: 形 `children M i = [j]`・`k` が `j` の最初の子（`Bad2` の行列を展開したもので偽）。`WCS` を使う成分の条件（`g ≤ Ω_{v′}` の代わりに `g < Ω_1`）は graftE で偽。
- これらの部分の以前の測定: `tmp/claude/measure_ws.py`、`tmp/wf/WfReM/hdropB.py`、`tmp/wf/WfDrE/pv2.py`。
- 数（79 集合、195,819 行列。例外 0）。形: 元の形の事例は 6,571 件で、すべて `k = x − 1`。だから深い形の事例は 0 件。弱い源が数える子を持つ事例は 0 件。bump 型の列での `WeakCS2` の事例: 22,934 件（`CS` が成り立つのは 21,113 件、`WCS2` だけなのは 1,821 件。`WeakCSBump` については `ε_0` についての数を見る）。`WeakCSUpg`: 166 件。要らなくなった `WeakCS2` の事例: 行 2 が 0 の `i = x − 1` が 32,494 件、`CS` が成り立つ上げの元が 903 件。そのほかの `WeakCS2` の事例: 0 件。
- `ε_0` についての数（`probe_small.py`。79 集合。ログ `log_small_cap1000.txt`）。bump 型の列での事例のうち、`v′(i) < ε_0` は 2,077 件（証明済み、`CS`）。`WeakCSBump` の事例はそのほかの 6,478 件: `CS` が成り立つのは 5,833 件、`WCS2` だけなのは 645 件。
- 上の紙の議論が示すのは前件のもとで `BadPos` が偽になることだけで、`BumpWeakShapeD` は前件がそろわないときにだけ成り立つ（2026-12-11 に読み直した。Lean にはない）。`i`（行 2 が 0 でない）と `j`（行 2 が `1`）で `chg_only_last` を使うと、`j` は `x` の前の `i` の最後の子、`k` は `M.take x` での `j` の最後の子なので、`k + 1 < x` から `x − 1` は `k` の真に下、`k` の数えない子の部分木の中にある。すると `v(k)` の弱い変化は `x − 1` から `k` の部分木を通って（`k` の昇格か bump の項を通って）来るしかないので、それを除くのは吸収についての主張で、[bump-abs](../bump-abs/README-ja.md)・[upg-abs](../upg-abs/README-ja.md) の種類であり、形の事実ではない。
- `WeakCSUpg` の裏にある一般形は偽（2026-12-11。`probe_domg.py`、`domg_sets.log`。11 集合の最初の 6 つ）。DomG: 行 1 が 0 でなく `P_1(i) ≠ P_0(i)` の列 `i` で、`a = v(P_1 i)` の段 `u ≤ a` の成分はどれも `a′ = v(P_0 i)` の段 `u` のある成分以下。行 2 が 0 でない列で偽（9 列 `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)` の `i = 7` ですでに: `a = ω`、`a′ = Ω_1`、`a` の段 `0` の成分 `1`）で、偽の `HVAncStd` と同じ。行 2 が 0 の列でも偽（`graft_family` で 1,878 例。37 列 `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,1,0)(5,2,1)(6,2,1)(7,1,0)(8,2,1)(9,2,1)(10,1,0)(11,2,1)(6,2,0)(5,2,1)(6,2,1)(7,0,0)(8,1,1)(9,1,1)(10,1,0)(8,1,0)(9,2,1)(10,2,1)(11,1,0)(12,2,1)(13,2,1)(6,2,0)(7,3,1)(8,3,1)(9,1,0)(10,2,1)(11,2,1)(12,1,0)(13,2,1)(8,3,0)`、`i = 36`、`P_1(i) = 28`、`P_0(i) = 29`）。`WeakCSUpg` の例では要る成分は `v(P_0 i)` にある（上の `../probe_wcu2.py`）ので、証明は `P_1(i)` と `P_0(i)` だけでなく、その形（`k = i + 1`、`v(k)` の弱い変化）を使う必要がある。
