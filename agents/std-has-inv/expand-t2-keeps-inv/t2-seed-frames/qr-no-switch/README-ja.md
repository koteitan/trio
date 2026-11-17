[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qr-no-switch

qr の場合: 種の束に欄 `pf.qr` はいらない（主張 `QRNoSwitchD` は不要）

状態: ✅ 証明済み

## 補題

最上位の定理の種の束に、欄 `pf.qr`（下の `QRNoSwitchD`）はいらない: 欄 `C2rP` と `C2r` だけの `SeedVFResV3R22Q` で足りる。未証明の補題を使わずに証明されている（2026-11-17、codex の作業 10。ここで確かめた）: `QRNoSwitchD` のただ 1 つの使う側 `qr_w1_of` は、それなしで成り立つ（`qr_w1_free`）。`SeedPFResV3R4` の欄 `qr` は `qrRelR_holds`。鎖のほかの欄は qr の場合を除いている（`seedPFResV3R4_of_C2r`）。最上位の定理 `translation_order_res33` と `translation_surj_res43`（`V3TopQR.lean`）は `SeedVFResV3R22Q` を取る。仮定 `hK6`（`C2Kids6`）も除いた。これは定理 `AQS.hK6_holds` である。

もう要らない主張 `QRNoSwitchD`: qr の場合: `P_0(x) = P_2(x) = r`、`x` へ上げる列がない、`CL M r = L′ ++ [c] ++ [x]`、`upg M (x − 1) ≠ none`。`T = M.take x`、`V = v(r)`、`B′ = spArg(V, 0, Σ_{d ∈ L′} o_M(d))`、`o_M(c) = ψ_s(y)`、`o_T(c) = ψ_s(y′)` とする。`B′ ≠ 0`、`y′ ≠ 0`、`y′ ≤ y`、`B′ < y`、`Ω_V < ψ_s(y)`（`M` で引き金が立つ）ならば、`B′ < y′`。証明はなく、反例も知られていない。

Lean: `SeedVFResV3R22Q`, `translation_order_res33`, `translation_surj_res43` (`V3TopQR.lean`)、`QRNoSwitchD` (`V3QRNoSwitchD.lean`), `QRNoSwitchC` (`V3QRNoSwitchC.lean`), `qr_c_facts`, `qr_c_unchanged`; consumer: `qr_w1_of` (`V3QRW1.lean`); `qr_w1_free`, `qrRelR_holds`, `SeedVFResV3R21Q`, `seedVFResV3R5_of_R21`, `seedVFResV3R5_of_Q`, `hVF5_of_Q` (`V3AQSQRFree.lean`、名前空間 `Ytosk.AQS`); `seedPFResV3R4_of_R19`, `seedPFResV3R4_of_C2r`, `hPF4_of_C2r` (`V3AQSQRFreePF.lean`); `order_noqr`, `inv3V3_noqr`, `surj_noqr`（このディレクトリの `draft_assembly_noqr.lean`。組み立ての前の下書き）

## ツリー

子はない。この補題は葉である。

## ポイント

- **この残りは落とせる。** `QRNoSwitchD` を使うのは 1 か所、`qr_w1_of`（`V3QRW1.lean`）だけである。そこでは `B = step V B′ (o_M c)`（`M` での `x` の前の `r` の状態）と `X = step V B′ (o_T c)`（`T` での `r` の状態）について `X ≤ B` を示し、「`M` では `c` で引き金が立ち、`T` では立たない」場合を除くためにこの残りを使っていた。その場合は `B = H(s, y)`、`B′ < y` で、`X = B′ + o_T(c) ≤ B′ + o_M(c) ≤ H(s, y)` が成り立つ: 1 つ目は `o_T(c) ≤ o_M(c)`（最後の列を除く補題の `PO`）、2 つ目は既存の項の補題 `add_le_H`（`SP.lean`: `b < y → b + ψ_s(y) ≤ H s y`）。よって引き金が切り替わっても切り替わらなくても `X ≤ B` である。証明済み: `qr_w1_free`（`V3AQSQRFree.lean`、緑、公理は `propext`・`Classical.choice`・`Quot.sound`）。
- 束から欄が消える仕組み。`SeedVFResV3R21Q` は `SeedVFResV3R21` から `pf.qr` を除いたもの。`seedVFResV3R5_of_Q` がそこから `SeedVFResV3R5` を作る: `SeedPFResV3R4` の欄 `qr`（`QRRelR`）は `qrRelR_holds`。ほかの欄はどれも仮定が qr の場合を除く（`q ≠ r`、または `x` への upgrade がある）ので、そこでは `pf.qr` は空に成り立ち、既存の鎖 `SeedVFResV3R21 → … → SeedVFResV3R5` が使える（`seedVFResV3R5_of_R21`）。要るのは `HSibColV2`（`HSibColV3` から出る）・`T2BelowAtV3U2`・`T2VRASeedC`・`T2VRAQNDom` で、これらは最上位の定理の仮定である。
- 同じことを欄 `pf` だけの段で（`V3AQSQRFreePF.lean`、緑）: `hPF4_of_C2r` は、`HSibColV3` と C2 の `r` の枠（`SeedFr QPF`、欄 `pf.C2r`）から、すべての `t = 2` の段で `SeedPFResV3R4` を与える。qn の場合の欄（`T2SeedQNDomF`・`T2VRAQNDom`）に触れない。`../qn-dom-f` によればこれらは今の形では偽なので、言い直されても `hPF4_of_C2r` はそのまま使える。`hVF5_of_Q` と下の組み立ての下書きは、これらを今の形のまま取る。
- `… → T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ)` の形の差し込みはできない。その型が `QRNoSwitchD` の主張そのものを含むからである。最上位の定理は `SeedVFResV3R5` の段から組み直す必要がある。`draft_assembly_noqr.lean`（緑。先頭に書いた命令で検査した。公理は `propext`・`Classical.choice`・`Quot.sound`）がこれを行う: `order_noqr`（順序保存、`translation_order_res10` 経由）、`inv3V3_noqr`（すべての標準形が `Inv3V3` を持つ。`inv3V3_res` … `inv3V3_res29` が private なので `inv3V3_all` 経由）、`surj_noqr`（`HCntRoot2` つきの全射。`translation_surj_res30L` … `res39` の鎖を前の 2 つの上で繰り返したもの）。どれも `hVF21` の代わりに `hVF21Q` を取り、`hK6` は取らない（`C2Kids6` は証明済み: `hK6_holds`、`../../c2-kids` を見よ）。順序の残り 17 個のうち 15 個が仮定として残り、その 1 つは欄が 1 つ減る。
- 不等式の項での確認（`term_xb.py`・`term_xb_big.py`）: 標準形の `s`、`y`、`y′ < y`、`B′ < y` について `B′ + ψ_s(y′) < H(s, y)`。`B′`・`y`・`y′` の大きさ 5 以下、`s` の大きさ 3 以下の 41,183,739 組すべてで失敗 0。大きさ 8 以下の乱択 1,281,426 組で失敗 0（うち 14,985 組は `B′` と `y` が `Ω_{s+1}` 以上の 0 でない部分を共有する）。
- 実例（`collect_qrd.py`、30 MB 未満の 74 集合）: `upg M (x − 1) ≠ none`、`B′ ≠ 0`、`M` で `c` の引き金が立つ相異なる行列が 547 個。すべてで `L′` の元は 1 つ、`o_T(c) ≠ o_M(c)`、`T` でも引き金が立ち（主張 `QRNoSwitchD` が成り立つ）、`X ≤ B`（`check_xb.py`）。
- 主張そのものを、記録済みの形の外でも試した（`gen_qrd.py`、ログ `gen_qrd_31.log`・`gen_qrd_32.log`）: 547 件と、そこから得た実例に乱択の手術（`r` より後ろの列の挿入・削除・変更・繰り返し。種 2 つでそれぞれ 40,000 回の試行。標準形の判定は yaBMS）をして、新しい実例を 6,474 個得た。すべてで `L′` の元は 1 つ、`o_T(c) ≠ o_M(c)`、`s = s′`、`B′ < y′` が成り立つ。`QRNoSwitchD` の反例は知られていない。
- 実例の形（`dshape.py`、ログ `dshape.log`。記録済みと生成した相異なる 6,873 件）: `r` の子はすべて `x` と同じ列である。`r` の子は 3 個（6,855 件）か 4 個（18 件）。`c` の前の兄弟 `d` はいつも下に書いた決まった形（部分木 `[d, d+1, d+2]`、`d + 1` は bump の子、`d + 2` は `c` へ上げる葉）である。手術では `d` が別の形の実例は出なかった。
- 主張そのものは「最後の葉の値の変化が引き金を切り替えない」という型である。隣の `../../c2-kids`（第 2 欄）は同じ型だったが、切り替わりを除かずに証明できた。どちらも項の事実 `add_le_H` を使う。
- 以前に証明済み: `B′ = 0` の場合。`s = s′`、`0 < y′ ≤ y`、引き金の第 2 成分（`qr_c_facts`）。`upg M (x − 1) = none` なら `c` の値は変わらない（`qr_c_unchanged`）。
- 以前に 197 件で測定（`tmp/claude/qr_gap.py`）: `y′ ◁ y`。`B′ < head(y′)`。`head(y)` は `c` の最初の数える子 `e1` での引き金の書き換え `H` から来る。`v(d) > v(e1)`。182 件: `c` の数える子は `e1` だけで、`x − 1` はその部分木にある。15 件: 数える子が 2 つで、head は変わらない。
- 兄弟 `d`（`L′` のただ 1 つの元）は形が決まっている（`tmp/claude/qr_d_shape.py`）: 部分木は `[d, d+1, d+2]`、`d + 1` は bump の子、`d + 2` は葉で `upg(d + 2) = c`、`c = d + 3`、`v(d + 2) = v(c)`。よって `B′ = o(d) = ψ_{v(d)}(0)`、`v(d) = v(r) + ω^(1 + ω^(ψ_{v(c)}(0)))`。主張は `c` だけの閾値の主張になる: `arg_M(c) > ψ_{v(d)}(0)` ならば `arg_T(c) > ψ_{v(d)}(0)`。
- 葉の置き換え（`tmp/claude/qr_subst.py`・`lsp.py`）: 197 件すべてで、`y′` は `y` の中の `ℓ = o_M(x − 1)` の出現の一部を `ℓ′ = o_T(x − 1)` に置き換えたもので、置き換えた出現は、`B′` と `y` が最初に違う位置より前にも、その真の上にもない。この 2 つの事実と項の補題から主張が出る。ただし、どちらもこの枠に特有の事実である。
- 主張そのものへの道でうまくいかなかったもの: (1) `◁` と成分の比較だけでは弱い（隙間のない例が 1 件）。(2) 「経路のどこかに `v(f) ≥ v(d)` の列 `f` があり、その上はすべて最初の数える子」という帰納法は成り立たない（そのような `f` がない 59 件、`f` が `T` で数える子を持たず `v` が変わる 102 件）。変化は bump の項を通して `v` にも入る（`tmp/claude/qr_path.py`）。(3) 経路に沿って head の形は保たれない（すべての段で保たれるのは 197 件中 39 件。`tmp/claude/qr_topshape.py`）。(4) 「葉の置き換えは安定」という一般の不変条件は、一般の場合には成り立たない。`o` が変わる列の 37〜77% は葉の置き換えになっていない（`x` が bump の子なら親の `v` の加数が消える。正規化で構造が変わる。例 `Ω_ω + 1 → Ω_1`）。
- `../../c2-kids` の鎖のエンジン（`c2_chain`、関係 `ORel`）からはこの主張は出ない: エンジンが与えるのは小さい側の値の上からの押さえ（`y′ ≤ y`、添字が同じ）で、この主張は `y′` の下からの押さえである。
- 主張そのものへの候補で、まだ試していないもの: 「`v` が変わる列の `v` の 0 でない引数は、最後の列を除いても 0 でない」を、最後の列を除く補題の入力（`VSmallNew`・`ua`）から出す。
- ほかのプローブ: `tmp/claude/measure_noswitch.py` … `measure_noswitch4.py`、`noswitch_ex.py`、`noswitch_path.py`、`noswitch_shape.py`。
