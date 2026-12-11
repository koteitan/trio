[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# agents

エージェントの作業ツリー。下の目的に向けた作業の構造を、補題ごとに 1 つのディレクトリで表す。

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 目的

**BMS（バシク行列システム）から拡張 Buchholz の ψ 関数への変換関数を、Ytosk 氏の方法に基づいて作る。**

- 関数は Ytosk 氏の翻訳 `eval` で、行列の各列の値 `v`・`o` で与えられる。出典はブログ記事
  [Algorithm that changes BMS matrices into ordinals up to SRO](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO)。
  Lean では `Ytosk/lean/Ytosk/` に定義してある。
- 定義域: SRO = `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(2,0,0)` より下の標準形の行列。SRO より下では 3 行で足りる。
  値域: 拡張 Buchholz の ψ 関数の標準形の項（`T ::= 0 | ψ_a(b) + c`。添字 `a` は項）。
- 「作る」とは、Lean で次を証明すること: `eval` は SRO より下のすべての標準形で定まり、順序を保ち、
  極限より下の標準形の項の全体への全射である。合わせると、`eval` は順序同型である。
- このリポジトリの当初の目的は、トリオ数列（3 行の BMS）の停止性の証明だった。BMS の停止性は、その後、
  別の方法で証明された（https://github.com/koteitan/bms-wo-sigma-1）。停止性はもうここの目的ではない。
  そのための作業はしない。

## 計画

未証明の補題を、目的まで、どの順に閉じるか。2026-11-16 に、取りまとめ役が書き直した。2026-11-15 の
ワークフロー（未証明の補題の組ごとに 1 人、15 人が並行。2026-11-16 の 02:05 にユーザーの指示で止めた）の
あとである。新しい順番の理由はステップ 1 にある。

**順番は変えてよい。** これは判断であって、決まりではない。理由があれば変える: 測定、うまくいかなかった道、
知られていなかった依存、もっと短い道。変えたら、下のステップと表を書き直し、理由をそのステップに書く。

未証明の補題を、どこまで試したか。これは状態の印とは別である。表の補題はすべて 🚨 である。

- 🧭 道が分かっている: Lean の証明はまだないが、測定は済んでいて、その方法は隣の場合で使えた。
- ❔ 未検討: 測定はした。今の形の証明は試していない。難しさは分からない。
- ⛔ 試して、置いてある: 証明を試して道がうまくいかなかったか、今の形が偽である。
  うまくいかなかった道は、その README にある。

### ステップ

1. **`Inv3V3` を直す。**
   - 最初にする理由: `std-has-inv` は偽である。標準形の行列 `Ytosk.AQN.Cex.N`（33 列、SRO 未満）には、
     `Inv3V3` を満たす付値がない（`not_inv3V3`、`V3AQNCex.lean`）。破れる欄は `vra`（`VSmallRAll`）と `fc`
     （`FrameClosed`）。したがって 17 個の順序の残りは同時には成り立たず（`res30_hyps_false`）、
     `std-has-inv` に頼る 🟡 はすべて、偽の主張からの含意である。不変条件を変えるまでは、今のツリーの葉を
     さらに閉じても目的に近づかない。
   - 破れる形は接ぎ木で、86 集合にはない。弱い欄の候補と、その上界を読む場所は
     [std-has-inv](std-has-inv/README-ja.md) のポイントにある。
   - 書き換える前に、`vra` と `fc` を読む宣言を列挙する（`frame-holds/draft_deps3.lean` と同じく到達可能性で）。
     それらを読まない証明はそのまま使える。
   - 同じ変更で: 何も読まない 6 つの欄を除く（`frame-unused`。欄と一緒に消した。
     書き換える宣言は `frame-holds/refactor.md` にある）。種の束の欄 `pf.qr` も除く。その唯一の使い手には
     要らない（[qr-no-switch](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qr-no-switch/README-ja.md)。組み立ての
     下書きは `qr-no-switch/draft_assembly_noqr.lean`）。
   - そのあと、[qn-dom-f](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qn-dom-f/README-ja.md) と
     [vra-qn-dom](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-qn-dom/README-ja.md) を述べ直す。前の形は接いだ
     標準形で偽だった（どちらも 2026-11-17 に、直した形で証明した）。
   - 2026-11-17 の状態（詳しくは [std-has-inv](std-has-inv/README-ja.md) のポイント）: 直した不変条件が main に
     入った（合流 `9859baef`）。`vra` は自分の段で強く、その下では `g ≤ B + Ω_s`。`fc` は `FrameDomW`。全体の
     ビルドは緑。接いだ行列の族（標準形 162,926 個）で、そのすべての欄と、落とす補題のすべての入力が成り立つ。
     同じ段で済んだこと: `hVD` を、ただ 1 つの使う側が読む形 `VDomN` に言い直した（族で失敗 0。葉
     [v-dom](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/v-dom/README-ja.md)）。`vra-qn-dom` は直した形で証明
     した。だから最上位の定理 `translation_order_res31` と `translation_surj_res41` には、もう仮定 `T2VRAQNDom`
     がない。続けて `qn-dom-f` を直した形で証明した（種の枠の `FrameDomW` には `s′` の成分の上界がいらない）。
     そこで種の束から欄 `qnDomF` を除いた: 最上位の定理は `translation_order_res32`・`translation_surj_res42`
     （`V3TopQNF.lean`）。続けて `qr-no-switch`: 欄 `pf.qr` はいらず、仮定 `hK6`（`C2Kids6`）は定理である。
     最上位の定理は `translation_order_res33`・`translation_surj_res43`（`V3TopQR.lean`）。最後に `frame-unused`
     （codex の作業 11、`frame-holds/refactor.md`）: `Inv3V3` から、前の `HFrameV3` だけが与えていた枠の欄 10 個を
     外した（欄は 13 個）。`HFrameV3` は段での主張 `QNFrameInputsL`（不変条件を持つ行列での `TP1LeafS`・`TPLoSX`・
     `AbsDSX`・`AbsUS`）になった。**ステップ 1 は済んだ。** 全体のビルドは緑（1616 jobs）。
2. **[lb-t2](eval-surjective/fsd-lower-bound/lb-t2/README-ja.md)（`HCntRoot2`）を組み立てる。** 2026-11-16 に codex が
   書き、取りまとめ役が確かめて済んだ: `V3LbT2Asm.lean`（`LbT2Asm.hCntRoot2_of_leaves`、`LbT2Asm.hCntRoot2_res`）と、
   `HCntRoot2` の代わりに葉 `c1-rules`・`c2-base` を取る最上位の定理 `translation_surj_res40`。`lb-t2` は 🟡。
3. **未証明の葉をすべて、直した不変条件のもとで、接いだ行列でも測り直す**: 86 集合に加えて、試験集合
   `qn-dom-f/graft3_matrices.txt`（標準形 4,793 個。`qn-dom-f/graft3.py` でさらに作れる）とその展開、および第 2 世代の
   `vra-copy-esc/gen2.py`。破れる葉は述べ直すか、分ける。
   - 理由: 反例は集合にない形から出た。集合だけで測った葉がいくつもある。分かっていること:
     [v-dom](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/v-dom/README-ja.md) の主張 `VDomU` は、接いだ行列 59 個で
     破れる（エージェント QN の測定。Lean ではない）。
   - 2026-11-17 の状態: 接いだ行列の族（`tmp/inv/graft_family.pkl`、標準形 162,926 個: `graft3_matrices.txt` の
     4,793 個、その `M[2]`・`M[3]`、`M[2]` のすべての接頭辞）で、最上位の仮定と多くの葉の probe を走らせた
     （`std-has-inv/probe_others_graft.py` と、[std-has-inv](std-has-inv/README-ja.md) のポイントにあるログ）。
     破れた今の主張は 2 つ: `VDomU`（`VDomN` に言い直し、失敗 0）と、葉 `fd-inputs`（`FDIn`、成分 480 個。親の
     `FDshAt` は成り立つ。`copyleaves_graft.log`）。測ったほかの主張は失敗 0 で、葉 `root-edge`・`moving-comps`・
     `copy-levels`・`c1-last-dom`・`c2-last-frame` と、全射の葉 `c1-rules`・`c2-base` も含む（`surj_graft.log`）。落とす
     補題の葉 `hard-gap`・`bump-weak-src`・`bump-abs`・`upg-abs`（`dropleaves_graft.log`）: probe は分類して失敗を
     見つけない。ただし `upg-abs` の道 `UpgSide` は、補題としては空虚な 59 件で破れる。これで開いた葉はすべて族で
     走らせた。
   - 2026-11-18: `fd-inputs` を `FDInW` に言い直し（族と `ext1x_t2`・`expP_t2_C`・`expP_t2` の全体で失敗 0）、`hFD` をそれに Lean で
     帰着した: 最上位の定理 `translation_order_res36`・`translation_surj_res46`（`V3TopFDW.lean`）。
   - 2026-11-19: 仮定 `hVD`（[v-dom](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/v-dom/README-ja.md)、その葉 `shifted-tail`）は要らない: ただ 1 つの使う側は
     `FDInW` の第 1 欄 `VDomF` で閉じる（codex の作業 16）。最上位の定理
     `translation_order_res37`・`translation_surj_res47`（`V3TopVF.lean`）。
     同じ日に `kag-prefix` の第 1 欄 `KA`（その葉 `root-edge`）も要らなくなった: 運びの case B は `FDInW` の第 2 欄
     `FDRootW` と `ka_split` で閉じる（codex の作業 17）。最上位の定理 `translation_order_res38`・`translation_surj_res48`
     （`V3TopKA.lean`）は `T2VRAK KAG2P` の代わりに `T2VRAK KG3`（`moving-comps`）を取る。続けて、トップの `c₀` での `C1Lit` を
     decP の兄弟の鎖に沿って証明し（codex の作業 18）、`hSC` を `C1TopNoKid`・`C1LitU`・`C1LevT`・`T2VRASeedCLast2` に替えた
     （codex の作業 19）: 最上位の定理 `translation_order_res39`・`translation_surj_res49`（`V3TopC1.lean`）。葉 `c1-last-dom` は
     より狭い 3 つの葉を持つ節になった。最後に `fd-inputs` を `V3ACpFFDLow.lean` の項の補題で `FDInWLow` に狭めた（codex の作業 20）:
     最上位の定理 `translation_order_res40`・`translation_surj_res50`（`V3TopFDLow.lean`）。さらに `C1LitU` を形の事実
     `C1UntopShape` と decP から証明した（codex の作業 21）: 最上位の定理 `translation_order_res41`・`translation_surj_res51`
     （`V3TopC1U.lean`）。
   - 2026-11-20: `C1TopNoKid` を `Inv3W` だけから証明した（トップの列の子はすべて bump の子。codex の作業 22、
     `V3C1NoKid.lean`）。`C1UntopShape` は偽（7 列の標準形。`std_b` のトップでない `c₀` 5,794 個のうち 2,481 個）なので、
     最上位の定理を `C1LitU` に戻した（`translation_order_res43`・`translation_surj_res53`、`V3TopC1LU.lean`）。
     続いて、`q − 1` から `c₀` への道に沿って「引数か添字」を運び、`C1LitU` を `C1UntopPath` と `C1Keep` から証明した
     （codex の作業 23〜26）: 最上位の定理 `translation_order_res44`・`translation_surj_res54`（`V3C1Keep.lean`）。
     続いて `C1Keep` を、より強い形の葉 `C1UntopPath2` と decP から証明した（codex の作業 27・28）: 最上位の定理
     `translation_order_res46`・`translation_surj_res56`（`V3C1KeepBot2.lean`）。行の規則 `RowK` をすべての標準形で証明し、
     `C1UntopPath2` の第 3 の部分を出した（codex の作業 29）: 最上位の定理 `translation_order_res47`・
     `translation_surj_res57`（`V3InvK.lean`）。C2 の場合の切り取り `C2QCutB`（葉 `c2-q-frame`）を、変わる呼び出しの鎖に沿って
     切り取りを運んで、道の形と局所的な切り取りの補題の付帯条件から証明した（codex の作業 33・34）: 最上位の定理
     `translation_order_res48`・`translation_surj_res58`（`V3C2ChainAsm.lean`）。同じ切り取りは `hBXU2`・`hSib3` とともに種の束
     `SeedVFResV3R22Q` の 2 つの欄を与えるので、仮定 `hVF21` を外した: 最上位の定理 `translation_order_res49`・
     `translation_surj_res59`（`V3TopNoVF.lean`）。側の条件の葉 `C2ChainSides` は偽と分かった（量化が bump の段の中間の列
     からの段も含み、そこで `s′ ≤ v_M(j)` が偽）ので、`res48`〜`res51` は偽の仮定を持っていた。側の条件を道の導出の段に置き直し、
     C2 の 2 枚の葉を 1 枚の `c2-chain-path` にした（codex の作業 38）。途中で根の欄、段の `v`、段の高さを証明した
     （codex の作業 36・37・39）: 最上位の定理 `translation_order_res53`・`translation_surj_res63`（`V3C2Level.lean`）。さらに `earlier`、
     bump の欄のリストの構造、一歩の条件を狭め（codex の作業 40〜43）、`RightEnd`・`AccLeP`・bump の値の欄まで減らした:
     最上位の定理 `translation_order_res57`・`translation_surj_res67`（`V3C2StepCore.lean`）。続いて右端の切り取りを運んで `RightEnd` を、
     低い最後の加数で `AccLeP` を証明した（codex の作業 44〜46）: 最上位の定理 `translation_order_res59`・`translation_surj_res69`
     （`V3C2AccLe.lean`）。そのあと道の形（数える段だけ、または 1 本の bump の段 `BumpOne`）を葉に入れ、その段で bump の値の欄を
     証明した（`V3C2BumpOne.lean`）: 最上位の定理 `translation_order_res60`・`translation_surj_res70`。この形も偽だった: `q − 1` は
     `r` の後の数えない子の下にもありうる（接ぎ木で見つけた 22 列の標準形）。topped な `c₀` から `q` までの `r` の子は bump の区画の
     兄弟の鎖をなし、その鎖では値が具体的に決まるので切り取りを直接証明した（`V3C2Sib.lean`）: 最上位の定理
     `translation_order_res61`・`translation_surj_res71`。最後に `AccLePHi` を 2 つの形の事実に帰着した（`V3C2AccHi.lean`）: 最上位の定理
     `translation_order_res62`・`translation_surj_res72`。topped の場合は、`decP` の C1 の補題と区画の子がただ 1 つであることから兄弟の
     鎖を組み立てた（`V3C2Take.lean`）: 最上位の定理 `translation_order_res63`・`translation_surj_res73`。bump の子の子がただ 1 つで
     あることは `SibDec` と `BumpLeaf` から: 最上位の定理 `translation_order_res64`・`translation_surj_res74`。bump の子がただ 1 つの子で
     あることは構造の事実 `BumpOnly`（新しい葉 `bump-only`）から: 最上位の定理 `translation_order_res65`・`translation_surj_res75`。
     2026-12-11 に `BumpOnly` を証明した（`V3C2BumpOnlyStd.lean`、`S1_std` から）: 最上位の定理 `translation_order_res66`・
     `translation_surj_res76`。葉 `c1-untop-path` は偽だった（`V3C1LinksCex.lean`、18 列の標準形）ので、`res47`〜`res67` と
     `res57`〜`res77` は偽の仮定に依る。そこで `C1LitU` を跳ぶ道に沿って直接証明した（`V3C1Jump.lean`）: 最上位の定理
     `translation_order_res68`・`translation_surj_res78`。`hP` も `hBO` も持たない。同じ日に `C1LevT` を `C1LevTM`（道の段を `M[n]` でなく `M` で取った同じ主張）に替えた（`V3C1LevM.lean`、
     `c1LevT_of_M`）: 最上位の定理 `translation_order_res69`・`translation_surj_res79`。続いて `C1LevTM` を枠ごとの `C1AncRwV`
     （`r` より上の数える枠で `M` で書き換えるなら `M.take x` でも書き換える）に帰着した（`V3C1LevA.lean`、`c1LevTM_of_ancV`、
     `anc_frame_take`）: 最上位の定理 `translation_order_res70`・`translation_surj_res80`。さらに添字の部分を証明して `C1AncRwY`
     （`o_M(c)`・`o_T(c)` の引数について `B < y ⇒ B < y′`。`c1AncRwV_of_Y`）を残した: 最上位の定理 `translation_order_res71`・
     `translation_surj_res81`。これらの形は偽（2026-12-11: 15 列の標準形で、根での `r` の枠が `M` では書き換え、`M.take x` では
     等しくなる）。`C1LevT` と `C1LevTM` は選択肢 `C1DomAt`（その段での `QVRAt` の結論）を足して書き直し、lit の道はそれを
     そのまま使う: 最上位の定理 `translation_order_res73`・`translation_surj_res83`（`V3C1LevX.lean`）。段の前提なしの `C1Lit`
     （`c1LitA_holds`）により、`C1LevTM` は `M` での `r` の道の段で `M.take x` での段でないところで `X₁` が閉じていること
     （`C1X1ClM`、`c1LevTM_of_cl`）に帰着する: 最上位の定理 `translation_order_res74`・`translation_surj_res84`。この閉包は
     `o_M(r)` の引数 `Y` について `X₁ ⊴ Y` から出る（`C1X1Lhd`。`M` での `path_arg` と Buchholz 氏の補題 3.4、
     `c1X1ClM_of_lhd`）: 最上位の定理 `translation_order_res75`・`translation_surj_res85`（`V3C1X1Lhd.lean`）。
     さらに `X₁ ⊴ Y` は `o_T(b) ⊴ o_M(b)` で終わる `r` の下の枠の鎖から出る（`C1ArgCh`、`argCh_lhd`）:
     最上位の定理 `translation_order_res76`・`translation_surj_res86`（`V3C1ArgCh.lean`）。鎖の欄のうち落とす補題から
     出るもの（同じ `v` と前の値、`T` での書き換えからの `M` での書き換え、`o_T(b)` の引数が `0` でないときの `PO` からの
     `⊴`）は証明した（`argCh_of_W`）。残りは `C1ArgChW`: 最上位の定理 `translation_order_res77`・
     `translation_surj_res87`（`V3C1ArgW.lean`）。鎖に沿った `M.take x` の数える子は `M` のものと同じ（`cl_C`、
     `cl_take_C`。鎖は `q` を通らない）なので、残りは `C1ArgChM`: 最上位の定理 `translation_order_res78`・
     `translation_surj_res88`（`V3C1ArgM.lean`）。`o_M(r)` の引数 `Y` は高い（`y_high`。`decP` は種の関係から）ので、
     残りは鎖だけの `C1ArgChY`: 最上位の定理 `translation_order_res79`・`translation_surj_res89`（`V3C1ArgY.lean`）。
     `M.take x` での書き換えは `M` での書き換えから出る（`trig_take_of_lt`。`lo` の枠では `lo_state_lt` により状態は `T` の
     引数より小さい）ので、残りは `M` で読む鎖 `C1ArgChY3`: 最上位の定理 `translation_order_res81`・
     `translation_surj_res91`（`V3C1ArgY3.lean`。より狭い `C1ArgChY2`（`translation_order_res80`・`translation_surj_res90`）は偽）。
     書き換える枠での引数の形は下から証明した（`argY3_of_Z`）ので、残りは `M` で書き換えない最初の枠まで下る鎖
     `C1ArgChZ`: 最上位の定理 `translation_order_res82`・`translation_surj_res92`（`V3C1ArgZ.lean`）。`nn` の
     `v(b)` についての欄は、落とすのが強いことから出る（`c1_drop_strong`: `v(q)` に依存する呼び出しの閉包に
     `deps_lhd_gen` を当てる。吸収は `q` と閉包の外では証明した）ので、残りは `C1ArgChZ2` と、閉包の他の列での吸収 `C1AbsW`:
     最上位の定理 `translation_order_res83`・`translation_surj_res93`（`V3C1Strong.lean`）。`nn` の段の欄は
     `P_1(b)` に狭めた（`c = P_1(b)` か、`b` の行 2 が `0` で `P_1(b) = r`）。値は鎖（沿って `v` は減らない）、
     昇格先（`c₀` か `q` までの `r` のより後の子。`c1_upg_target`）、その列（`c1_child_col`）、`HSibColV3`
     から出るので、残りは `C1ArgChZ4`: 最上位の定理 `translation_order_res84`・`translation_surj_res94`
     （`V3C1ArgZ4.lean`）。段の欄は `v_T(b) = v_M(b)` も許す。`r` の子はどれも `P_1 = r`（`c1_par1_child`）
     なので、最初の枠 `(r, c₀)` では段の欄が成り立ち、残りは `C1ArgChZ5`（書き換える最初の枠のあとの `c₀` からの鎖と、
     その枠の欄 `B_M < arg_T(c₀)`）: 最上位の定理 `translation_order_res85`・`translation_surj_res95`
     （`V3C1ArgZ5.lean`）。行 2 が 0 でない `c` の数える子 `b` は `P_1(b) = c`（`par1_of_rowJ`、`RowJ` から）、
     行 2 が `0` で昇格しないときは `ArgChZ2` の欄が成り立つ（昇格先がない）ので、残りは `C1ArgChZ7`（段の欄は
     行 2 が `0` で `b` が昇格するところだけ）: 最上位の定理 `translation_order_res87`・`translation_surj_res97`
     （`V3C1ArgZ6.lean`、`V3C1ArgZ7.lean`）。`D = DepS M {v(q)}` の外では吸収なしで `T` と `M` の値が等しく
     （`c1_off`）、行 2 が `0` の `q` 以外の `D` の列は `q`（そのとき `P_1 = r`）か `D` の中の `b + 1` に昇格する
     （`c1_depv_e2zero`）ので、残りは `C1ArgChZ8`（段の欄は `b` が `b + 1` に昇格し `v(b + 1)` が `D` にあるところ
     だけ。11 集合にそのような止まる枠は 0 個）: 最上位の定理 `translation_order_res88`・`translation_surj_res98`
     （`V3C1ArgZ8.lean`）。その最後の場合も証明した（`lev_field_Z9`）: `b + 1` は `m = P_1(b)` の子で、`m` は `c`、
     `r`、または `c` より上の鎖の列。最後の場合、`b` への道の上の `m` の子 `c'` は `b + 1` と同じ列なので
     （`R1S`・`SibDec`・`Z2`）、`v(b + 1) ≤ v(c') ≤ v(c)`（`sibColW_far`）。鎖に段の欄はなくなり、残りは
     `C1ArgChZ9`（書き換える枠の欄 `B_M < arg_T(b)` だけ）: 最上位の定理 `translation_order_res89`・
     `translation_surj_res99`（`V3C1ArgZ9.lean`）。場合 C2 では道の欄 `hiSame` が形の欄 `hiShape`（`d` は `b` と同じ列、
     `b` は親 `a` に昇格、`CL(d) ≠ []`。`upg_eq_of_sib_col`・`v_upg_eq`）から出る: 葉 `C2ChainPathR16`、最上位の定理
     `translation_order_res90`・`translation_surj_res100`（`V3C2HiShape.lean`）。そのような段はいつも `c₀` から出る最初の段で、
     形は `P_1(b) = P_1(d) = r` から出る（`c0_child_col`・`upg_of_anc_target`）: 葉 `C2ChainPathR17`（欄 `hiPar`:
     `a = c₀`、`P_1(b) = P_1(d) = r`、`CL(d) ≠ []`）、最上位の定理 `translation_order_res91`・`translation_surj_res101`
     （`V3C2HiPar.lean`）。`RootHiSame` は `col(d) = col(c₀)`、行 2 が 0 でないこと、`bumpW(d) = bumpW(c₀)` から出る
     （`v_eq_of_sib_bumpW`）: 葉 `C2ChainPathR18`（`RootHiBW`）、最上位の定理 `translation_order_res92`・
     `translation_surj_res102`（`V3C2RootBW.lean`）。`d` と `c₀` の bump の部分木は写しで、写しの部分木は値が同じ
     （`subCopy_val`、順位の帰納法）: 葉 `C2ChainPathR19`（形 `RootHiCopy`）、最上位の定理 `translation_order_res93`・
     `translation_surj_res103`（`V3SubCopy.lean`）。
4. **葉を証明する**。材料を共有する組ごとに:
   - 全射: `c1-rules`、`c2-base`
   - `t = 0`: `abs-weak`、`s2-comp`、`s2-seed-abs`、`s3-comp`、`s3-seed-abs`
   - `t = 1`: `t1-qr-inputs`、`keep-upg`、`qn-bad-calls`、`qn-closure-frames`、`qn-carry`
   - すべての標準形について: `frame-qn`、`frame-leaf`、`hard-gap`、`bump-weak-src`、`bump-abs`、`upg-abs`
   - `t = 2`: `t2-seed-facts`、`t2-absorb`、`c2-chain-path`。`fd-inputs`、
     `moving-comps`。`c1-arg-chain`、`c1-drop-abs`、`c2-last-frame`、`copy-levels`
5. **目的。** 🚨 と ❌ がなくなれば、2 つの最上位の定理は仮定を持たず、`eval` は順序同型である。

### 未証明の補題

ツリーの未証明の葉のすべて。ステップの順に並べてある。「3 → 4」は、ステップ 3 で測り直し、ステップ 4 で証明する
という意味である。

| ステップ | 補題 | 試した度合い | 分かっていること |
|---|---|---|---|
| 3 → 4 | [c1-rules](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/bump-c/c1-rules/README-ja.md) | 🧭 | `q` からの流れの枠の規則 2 つ（`C1RuleCA`、`C1RuleBA`）。`A` と `A.take x` についての主張。規則の実例 約 86,000 個で失敗 0。枠の補題を 1 つ証明済み（`c1RuleC_frame`） |
| 3 → 4 | [c2-base](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/bump-c/c2-base/README-ja.md) | ❔ | 場合 C2 の基 `(o, r)` での関係。4,080 組で失敗 0。先に C2 の値の定理 `X_n = sh^(n−1)(X_1)` を示す |
| 3 → 4 | [abs-weak](std-has-inv/expand-t0-keeps-inv/t0-absorb/abs-weak/README-ja.md) | ❔ | `T0AbsWeakRes4`。534,616 行列の標本で、吸収が破れる 23 列のすべてで悪い形 `BadShape1` が成り立つ |
| 3 → 4 | [s2-comp](std-has-inv/expand-t0-keeps-inv/t0-seeds/s2-weak/s2-comp/README-ja.md) | ⛔ | `T0S2CompW`。`M` と `M.take x` についての主張。弱い配置 9,388 個で失敗 0。和の段の形はこれに Lean で帰着した |
| 3 → 4 | [s2-seed-abs](std-has-inv/expand-t0-keeps-inv/t0-seeds/s2-weak/s2-seed-abs/README-ja.md) | ❔ | `T0SeedAbsGW`。前提の実例が集合にないので、主張は試されていない |
| 3 → 4 | [s3-comp](std-has-inv/expand-t0-keeps-inv/t0-seeds/s3-weak/s3-comp/README-ja.md) | ⛔ | `T0S3CompW`。`M` と `M.take x` についての主張。79 集合で弱い配置 914 個、失敗 0 |
| 3 → 4 | [s3-seed-abs](std-has-inv/expand-t0-keeps-inv/t0-seeds/s3-weak/s3-seed-abs/README-ja.md) | ❔ | `T0SeedAbsPW`。前提の実例は 1 つ（38 列）で、窓が空なので成り立つ |
| 3 → 4 | [t1-qr-inputs](std-has-inv/expand-t1-keeps-inv/t1-qr-inputs/README-ja.md) | ⛔ | 欄ごと（`ua`、`loc` の (a)〜(e)、`vsf`）に使い手と合わせて調べた。失敗 0。Lean での帰着はない。行き詰まった道は README にある |
| 3 → 4 | [keep-upg](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/qn-upg-parent/keep-upg/README-ja.md) | 🧭 | `KeepUpg`（または `EqUpg`）: 7,116,382 行列で例外 0。2026-11-20 に `KeepRow2`（keep の枠では `i` の行 2 が 0 でない）に狭めた（構造の部分 `upg_of_shape` と `e1(c) = e1(i)` は証明済み、codex の作業 30〜32）。調べた欄をすべて満たす非標準形が `KeepUpg` を破るので、値による議論か、運ぶ欄を新しく足す必要がある |
| 3 → 4 | [qn-bad-calls](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/qn-bad-calls/README-ja.md) | ⛔ | 残りは欄 `window` だけ。悪い呼び出しは `graftQ1`〜`Q3` にしかない。試した考えは 1 つで、偽だった |
| 3 → 4 | [qn-closure-frames](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/qn-closure-frames/README-ja.md) | ❔ | 種に悪い呼び出しがあるときの欄 `rest`。悪い呼び出しがなければ中身がない（証明済み） |
| 3 → 4 | [qn-carry](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/qn-carry/README-ja.md) | ❔ | 種に悪い呼び出しがあるときの欄 `carry`。悪い呼び出しがなければ証明済み（`carry_clean`） |
| 3 → 4 | [frame-qn](std-has-inv/frame-holds/frame-qn/README-ja.md) | ❔ | 同じ種類の欄 3 つ（`X` 未満の項が `[fsD(X, seed), X)` に入らない）。528,081 枠で失敗 0。項の事実である実例は証明済み（`V3AFrTerm`、`V3AFrHole`） |
| 3 → 4 | [frame-leaf](std-has-inv/frame-holds/frame-leaf/README-ja.md) | 🧭 | 和の接頭辞の形 `TP1LeafPfx` から出る（`tp1LeafG_of_pfx`、証明済み）。測った葉の組 2,234 個はすべてこの形。形そのものは証明していない |
| 3 → 4 | [hard-gap](std-has-inv/drop-keeps-inv/hard-gap/README-ja.md) | ⛔ | 尾の形に狭めた（`hard_tail`、`hard_sub`、緑）。偽の項の形が見つかった: `cs` での関係だけからは、尾の残りのどちらの部分も出ない |
| 3 → 4 | [bump-weak-src](std-has-inv/drop-keeps-inv/bump-weak-src/README-ja.md) | ❔ | ほとんどの場合は証明済み。残り: `WeakCSUpg`（166 実例、形は 1 つに決まっている）と、紙の上では起きない深い形（Lean ではない） |
| 3 → 4 | [bump-abs](std-has-inv/drop-keeps-inv/bump-abs/README-ja.md) | ❔ | `ε_0` 未満と、失う葉の bump の子の場合は証明済み。残り `BumpAbsR` は 991 実例で失敗 0 |
| 3 → 4 | [upg-abs](std-has-inv/drop-keeps-inv/upg-abs/README-ja.md) | ❔ | `ε_0` 未満と、`V` が `v(P_0(x − 1))` の接頭辞の場合は証明済み。1 つにまとめた強い形 `UpgSide` は 106,944 実例すべてで成り立つ |
| 3 → 4 | [t2-seed-facts](std-has-inv/expand-t2-keeps-inv/t2-below/t2-seed-facts/README-ja.md) | 🧭 | 種の欄 4 つは 1 つの関係 `SeedRelN` から出る（証明済み）。場合 sv では `M` と `M.take x` についての `SVFs2` に帰着した。失敗 0 |
| 3 → 4 | [t2-absorb](std-has-inv/expand-t2-keeps-inv/t2-below/t2-absorb/README-ja.md) | ❔ | bump の項が下がる bump 型の列でだけ要る。列の実例 4,799,784 個を測って失敗 0 |
| 3 → 4 | [c2-chain-path](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/c2-q-frame/c2-chain-path/README-ja.md) | 🧭 | `C2ChainPathR14`（2026-11-20）: topped の場合は何も求めない（兄弟の鎖は証明した補題と `BumpOnly` から組み立てる。`BumpOnly` は 2026-12-11 に証明）。そうでなければ`c₀` から `q − 1` への数える段の道（`hiSame`、`RootHiSame` つき。形の事実で、`AccLePHi` はこれらに帰着した。3 つ目の形の事実 `tgt` は道から出る。2026-12-11 に証明、`V3C2Tgt.lean`、最上位の定理 `res72`・`res82`）。偽の `C2ChainSides`、`C2ChainShape`、`C2ChainPathR9`（`q − 1` は `r` の後の数えない子の下にもありうる）を置き換える。同じ日に証明した（codex の作業 36〜46、`V3C2BumpOne.lean`、`V3C2Sib.lean`）: すべての側の条件、兄弟の鎖に沿った切り取り、`hiSame`・`RootHiSame` からの `AccLePHi`。残り: 形の事実。C2 の行列 12,298 個で失敗 0。2026-12-11 に `hiSame` を形の欄 `hiShape`（`d` は `b` と同じ列、`b` は親 `a` に昇格、`CL(d) ≠ []`。2,018 例で失敗 0）に帰着した（`V3C2HiShape.lean`、最上位の定理 `res90`・`res100`）。さらに `hiPar`（`a = c₀`、`P_1(b) = P_1(d) = r`、`CL(d) ≠ []`。2,056 段で失敗 0）に帰着した（`V3C2HiPar.lean`、最上位の定理 `res91`・`res101`）。`RootHiSame` の根の一歩 1,049 か所では `d` と `c₀` の列・`P_1`・`bumpW` が同じで、`RootHiSame` をそれに帰着した（`RootHiBW`: `col(d) = col(c₀)`、行 2 が 0 でない、`bumpW(d) = bumpW(c₀)`。根の一歩 1,087 で失敗 0。`V3C2RootBW.lean`、最上位の定理 `res92`・`res102`）。さらに形 `RootHiCopy`（`d` と `c₀` の bump の部分木が写し。`subCopy_val`。根の一歩 1,087 で失敗 0。`V3SubCopy.lean`、最上位の定理 `res93`・`res103`）に帰着した。写しは C2 の枠でだけ成り立つ（同じ局所的な形は外で偽）。道の候補は `SibSubDec`（兄弟の部分木は列の並びとして減らない。8,886,361 組で失敗 0）と前件からの `seq(c₀) ≥ seq(d)`（分かっていない）。前件のもとで最後の 2 つの数える子の部分木は `r`（根の段 1,121）でも `c₀`（段 2,074）でも等しいので、1 つの主張で `hiPar` と `RootHiCopy` をまとめられる。数える段の道の C1 版（`C1UntopLinks`）は 18 列で偽（`V3C1LinksCex.lean`）。その行列の近くを探したが C2 の破れはなかった |
| 3 → 4 | [fd-inputs](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/fd-shift/fd-inputs/README-ja.md) | ❔ | `FDInWLow`（2026-11-19 に狭めた。codex の作業 20。作業 15 の `FDInW` から）: `V` より下で、吸収される `V′` の加数と、失われた `V` の成分。`hFD`・`hVD`・`KAG2P` の第 1 欄を置き換える（最上位の定理 `res40`・`res50`）。3 つの集合に残るのは第 1 欄の成分 105 個（`ext1x_t2`）だけで、第 2 欄は失われた成分に届かない。`FDInW` そのものは `expP_t2` の全体でも失敗 0 |
| 3 → 4 | [moving-comps](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/kag-prefix/moving-comps/README-ja.md) | ⛔ | `KG3`。`KG2` の制限（86 集合で失敗 0）。道は見つかっていない |
| 3 → 4 | [c1-arg-chain](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom/c1-lev-t/c1-arg-chain/README-ja.md) | ❔ | `C1ArgChZ9`（2026-12-11 から `translation_order_res89`・`translation_surj_res99` が取り、そのあとの最上位の定理 `translation_order_res93`・`translation_surj_res103` まで取る）: 書き換える最初の枠 `(r, c₀)` のあとの `c₀` からの鎖で、`pre` が空でなく引数がどちらも高い書き換える枠での欄 `B_M < arg_T(b)` だけ（11 集合で 36 枠、すべて最初の枠で、すべて `pre = [d]`、`CL(d) = []`。なので欄は `Ω_{v(d)} < arg_T(c₀)`。`frame-qn` の欄と同じく「`arg_M(c₀)` 未満の項は `[arg_T(c₀), arg_M(c₀))` にない」という主張）。接ぎ木 24,117 個では `arg(c₀)` の最初の添字は `M` でも `T` でも `c₀` の下の 1 つの列 `e` の `v(e)` で、欄が落とす操作の主張になるのは `v(e)` が下がるところ（6,375）だけ、そこでは「`v(d)` は `[bumpW_T(e), bumpW_M(e))` にない」で `C1AbsW` と同じ形（2026-12-11）。段の欄は証明した（`lev_field_Z9`）。前は `C1ArgChZ8`: 下の `C1ArgChZ7` で、段の欄を `b` が `b + 1` に昇格し `v(b + 1)` が `D = DepS M {v(q)}` にあるところだけにしたもの（`D` の外では値が保たれる、`c1_off`。`D` では昇格先は `q` か `b + 1`、`c1_depv_e2zero`）。11 集合の止まる枠にこの種のものはない。`C1ArgChZ7`: 書き換える最初の枠 `(r, c₀)` のあとの `c₀` からの鎖 `ArgChZ7` と、その枠の欄 `B_M < arg_T(c₀)`（書き換えない最初の枠では段の欄が成り立つ: `r` の子はどれも `P_1 = r`、`c1_par1_child`）。`ArgChZ7` は段の欄を、行 2 が `0` で `b` が昇格するところだけで求める（`v_T(b) = v_M(b)`、`P_1(b) = c` か `P_1(b) = r`）: 行 2 が 0 でなければ `RowJ` から `P_1(b) = c`（`par1_of_rowJ`）、昇格しなければ昇格先がない。測定: そのような止まる枠では `b` は `q`（1,803）か `c₀`（49）に昇格し、`P_1(b) = r`。前は `ArgChZ4`。`ArgChZ4` は `C1ArgChZ` の `r` の下の枠の鎖から欄 `v_T(b) ⊴ v_M(b)` を除き（`c1_drop_strong`）、段の欄を `P_1(b)` に狭めたもの: 最後の枠で `v_T(b) = v_M(b)` か、`c = P_1(b)` か、`b` の行 2 が `0` で `P_1(b) = r`。値は出る（`argZ2_of_Z4`: 鎖に沿って `v` は減らない。`b` の昇格先は `c₀` か `q` までの `r` のより後の子（`c1_upg_target`）で、どれも `q` の列を持つ（`c1_child_col`）。`HSibColV3`）。その欄のほかの残り: `pre` が空でなく引数がどちらも高い `tt` の枠での `B_M < arg_T(b)`（`descA_unt`・`descA_l15`・`std_b` で 1・1・34 枠。すべて最初の枠 `(r, c₀)`）。11 集合の C1 の行列で失敗なし |
| 3 → 4 | [c1-drop-abs](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom/c1-lev-t/c1-drop-abs/README-ja.md) | ❔ | `C1AbsW`（同じ最上位の定理が取る）: C1 の行列を落とした `M.take x` の吸収 `AbsAt` の、行 1 と行 2 が 0 でない `D = DepS M {v(q)}` の列 `i ≠ q` の部分（`q` と `D` の外では証明済み）。11 集合で前件は `i ≠ q` では一度も成り立たない: bump 項が変わる 247,376 列で、`v(P_1 i)` の加数は 2 つの bump 項の間に入らない。落とす補題の入力からは弱い選択肢つきでしか出ない（`BumpAbsCB2`） |
| 3 → 4 | [c2-last-frame](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c2-last-frame/README-ja.md) | ❔ | 922 組で失敗 0。`c1-last-dom` のやり方では `M` だけの主張に帰着できない。証明は試していない |
| 3 → 4 | [copy-levels](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-copy-esc/esc-with-vra/copy-levels/README-ja.md) | ❔ | 道に沿ってどの枠が書き換わるか。184,452 組と 190,795 組で例外 0。Lean で狭い残り 2 つに帰着した: 写しの根の道の段（`T2VRACopyLevRt2`）と、守られた列の下の守られない列（`T2VRACopyLevU`） |

## ツリー

印:

- ✅ Lean で証明済みで、その下に未証明の仮定がない。
- 🟡 帰着済み: このツリーの、まだ未証明のほかの補題から Lean で証明済み。その補題は、子か、`## ツリー` の
  「依存」に挙げた補題である。子孫に 🚨 がない 🟡 の補題は、そのディレクトリの中に作業が残っていない。
- 🚨 未証明。Lean では最上位の定理の仮定になっているか、まだ述べていない。
- ❌ 偽: Lean で反例を示した。その README に、どこで破れるかと、何で置き換えうるかを書く。❌ の補題に頼る
  🟡 の補題は偽の主張からの含意であり、❌ の補題を正しい主張に置き換えるまで何も示さない。

ツリーの全体（ほかの README は直接の子だけを載せる）:

- ✅ [eval-defined](eval-defined/README-ja.md) — 標準形 `M ≠ SRO` で `eval(M)` が定まる
- 🟡 [std-has-inv](std-has-inv/README-ja.md) — 標準形 `M`（`≠ SRO`、`≠ []`）は値の不変条件 `Inv3V3` を持ち、`eval(M[n]) < eval(M)`
  - ✅ [base-has-inv](std-has-inv/base-has-inv/README-ja.md) — `SRO[n]` は不変条件を持つ
  - 🟡 [frame-holds](std-has-inv/frame-holds/README-ja.md) — 段 `t = 1`、`q ≠ r` の枠の事実は、不変条件を持つすべての標準形で成り立つ（`HFrameV3`）
    - 🚨 [frame-qn](std-has-inv/frame-holds/frame-qn/README-ja.md) — 枠 `t = 1`・`q ≠ r` の 3 欄が、すべての標準形で成り立つ（`HFrameQN`）
    - 🚨 [frame-leaf](std-has-inv/frame-holds/frame-leaf/README-ja.md) — 切り口の極限の葉が、すべての標準形で `s < fsD(k, η)` を満たす（`HFrameLeaf`）
  - 🟡 [drop-keeps-inv](std-has-inv/drop-keeps-inv/README-ja.md) — 最後の列を除く補題の入力が、すべての標準形の最後の列で成り立つ（`HDropInputsV3`）
    - ✅ [vst-from-drop](std-has-inv/drop-keeps-inv/vst-from-drop/README-ja.md) — 入力 `vst`（`VSmallNew`）は、子での最後の列を除く補題の結論と `M` の `VSmallF` から出る
    - 🚨 [hard-gap](std-has-inv/drop-keeps-inv/hard-gap/README-ja.md) — 子の高い部分が下がる書き換えの枠で、新しい引数の成分のうち古い子より大きいものは、新しい状態以下（`HHardGap`）
    - 🚨 [bump-weak-src](std-has-inv/drop-keeps-inv/bump-weak-src/README-ja.md) — `x` が数える子のとき bump の子の下に深い弱い源はなく、弱く変わった `v′` は bump 型の列と上げの元で弱い成分の条件を満たす（`HBumpWeakSrc`）
    - 🚨 [bump-abs](std-has-inv/drop-keeps-inv/bump-abs/README-ja.md) — 変わる bump の項で、`ε_0` 以上かつ葉の bump の子が消える場合を除いて、`v(P_1 i)` の加数は `◁` で吸収される、または弱い道が成り立つ（`HBumpAbs`）
    - 🚨 [upg-abs](std-has-inv/drop-keeps-inv/upg-abs/README-ja.md) — `x − 1` の上げが消えるところで、`ε_0` 以上では、`v(P_1(x − 1))` の加数は `◁` で吸収される、または弱い条件が成り立つ（`HUpgAbsC`）
  - 🟡 [expand-t0-keeps-inv](std-has-inv/expand-t0-keeps-inv/README-ja.md) — 型 `t = 0` の展開は不変条件を保ち、値を下げる
    - 🟡 [t0-absorb](std-has-inv/expand-t0-keeps-inv/t0-absorb/README-ja.md) — `t = 0` の吸収の入力（`T0AbsWU`）
      - ✅ [bump-mono](std-has-inv/expand-t0-keeps-inv/t0-absorb/bump-mono/README-ja.md) — `r` より前の呼び出しの値は `M.take x` から `M[n]` で減らない（`t0_mono_eng`、`t0_mono_base`）
      - 🚨 [abs-weak](std-has-inv/expand-t0-keeps-inv/t0-absorb/abs-weak/README-ja.md) — 落とす側の吸収が破れる列で: `M[n]` での `AbsAt` か 2 つの形のどちらか（`T0AbsWeakRes`、`T0AbsWeakRes4`）
      - ✅ [not-bump-kid](std-has-inv/expand-t0-keeps-inv/t0-absorb/not-bump-kid/README-ja.md) — 悪い列の親は bump の子でない（`NotBumpKidXU`、`notBumpKidXU_struct`）
    - 🟡 [t0-seeds](std-has-inv/expand-t0-keeps-inv/t0-seeds/README-ja.md) — `g = P_0(r)` のまわりの値は `M[n]` で `◁` の意味で下がる（`T0SeedsN`）
      - ✅ [s1-node](std-has-inv/expand-t0-keeps-inv/t0-seeds/s1-node/README-ja.md) — S1: `r` が `g` の数える子のとき、`o(g)` は節として `RClaimU` つきで下がる（`t0_S1_step`）
      - 🟡 [s2-weak](std-has-inv/expand-t0-keeps-inv/t0-seeds/s2-weak/README-ja.md) — `r` の子が `M.take x` で弱く変わるとき、または `g` で落とす側の吸収が破れるときの S2（`T0SeedS2R`）
        - 🚨 [s2-comp](std-has-inv/expand-t0-keeps-inv/t0-seeds/s2-weak/s2-comp/README-ja.md) — `r` の弱く変わる子 `k` で、`v_τ(k)` の成分は `0` か `v_M(k)` の成分以下（`T0S2CompW`）
        - 🚨 [s2-seed-abs](std-has-inv/expand-t0-keeps-inv/t0-seeds/s2-weak/s2-seed-abs/README-ja.md) — `g`（`r` がその bump の子）で落とす側の吸収が破れる所でも `AbsAt M M[n] g`（`T0SeedAbsGW`）
      - 🟡 [s3-weak](std-has-inv/expand-t0-keeps-inv/t0-seeds/s3-weak/README-ja.md) — `r` での落としが弱いとき、または `p` で落とす側の吸収が破れるときの S3（`T0SeedS3R`）
        - 🚨 [s3-comp](std-has-inv/expand-t0-keeps-inv/t0-seeds/s3-weak/s3-comp/README-ja.md) — `r` での落としが弱いとき、`v_τ(r)` の成分は `0` か `v_M(r)` の成分以下（`T0S3CompW`）
        - 🚨 [s3-seed-abs](std-has-inv/expand-t0-keeps-inv/t0-seeds/s3-weak/s3-seed-abs/README-ja.md) — `p`（`g` がその bump の子）で落とす側の吸収が破れる所でも `AbsAt M M[n] p`（`T0SeedAbsPW`）
  - 🟡 [expand-t1-keeps-inv](std-has-inv/expand-t1-keeps-inv/README-ja.md) — 型 `t = 1` の展開は不変条件を保ち、値を下げる
    - 🚨 [t1-qr-inputs](std-has-inv/expand-t1-keeps-inv/t1-qr-inputs/README-ja.md) — `t = 1`・`q = r` の局所の入力（`HQRInputsStepV3`）
    - 🟡 [t1-qn-inputs](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/README-ja.md) — `t = 1`・`q ≠ r` の局所の入力（`HQNInputsV3`）
      - 🟡 [qn-upg-parent](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/qn-upg-parent/README-ja.md) — `D` の `v` の呼び出しでバンプ項が `o(r)` のものがあり、`o(P_0 r)` が `D` に入って `o(r)` に等しいなら、`r` は `P_0(r)` へ上げる（`upgR`、`QnUpgR`）
        - 🚨 [keep-upg](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/qn-upg-parent/keep-upg/README-ja.md) — 数える子の引数を、列の添字のまま保つ枠は、その列へ上げる子の枠である（`KeepUpg`）
      - 🚨 [qn-bad-calls](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/qn-bad-calls/README-ja.md) — 種の段に悪い呼び出しがあるとき: 悪い呼び出しでの窓の項は `◁ A`（`window`）
      - 🚨 [qn-closure-frames](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/qn-closure-frames/README-ja.md) — 種の段に悪い呼び出しがあるとき: `M[n]` で、悪い呼び出しの閉包の枠での 3 条件（`rest`、`ResT1Bv`）
      - 🚨 [qn-carry](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/qn-carry/README-ja.md) — 種の段に悪い呼び出しがあるとき: `M[n]` での、運ぶ 8 欄と根の順序（`carry`、`StepT1Carry`）
  - 🟡 [expand-t2-keeps-inv](std-has-inv/expand-t2-keeps-inv/README-ja.md) — 型 `t = 2` の展開は不変条件を保ち、値を下げる
    - 🟡 [t2-below](std-has-inv/expand-t2-keeps-inv/t2-below/README-ja.md) — `M[n]` の `x` より前の種の列（`T2BelowAtV3U2`）
      - 🚨 [t2-seed-facts](std-has-inv/expand-t2-keeps-inv/t2-below/t2-seed-facts/README-ja.md) — 各 `M[n]` の種 `r` で: `o_M(r)` と `o_N(r)` の引数の関係 `SeedRelN`（sv の場合は基本列の基と 1 つずらし `SVFs2`）。C の場合は `r` の数える子の減少も（`T2BelowSeedAtI`）
      - 🚨 [t2-absorb](std-has-inv/expand-t2-keeps-inv/t2-below/t2-absorb/README-ja.md) — `t = 2` の吸収の入力、`bnd = x`。bump の項が下がる列で（`T2BelowAbsAtW`）
    - 🟡 [t2-seed-frames](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/README-ja.md) — すべての `M[n]` での種の列の枠（`SeedVFResV3R21`）
      - ✅ [qr-no-switch](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qr-no-switch/README-ja.md) — qr の場合: 種の束に欄 `pf.qr` はいらない（主張 `QRNoSwitchD` は不要）
      - 🟡 [c2-root-frames](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/README-ja.md) — C2 の場合: すべての `M[n]` で `r` の枠が種の性質を満たす（`SeedFr QPF`・`SeedFr QVF`）
        - 🟡 [c2-q-frame](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/c2-q-frame/README-ja.md) — C2 の場合: `M[n]` での `q` の前の状態は、`M` での `r` の状態の部分項 1 つを置き換えたものである（`C2QCutB`）
          - ✅ [bump-only](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/c2-q-frame/bump-only/README-ja.md) — すべての標準形: 子が親の行 1 に届く bump の子は、親のただ 1 つの子（`BumpOnly`）
          - 🚨 [c2-chain-path](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/c2-q-frame/c2-chain-path/README-ja.md) — C2 の場合: `c₀` が topped でなければ、 `c₀` から `q − 1` への道が数える段だけ（`q − 1` 以外の行き先は数える子を持つ）で、高い最後の加数で前の数える子があれば、最後の前の子の添字は行き先の添字に等しい（`C2ChainPathR14`。最上位の定理は行き先の部分を証明した `C2ChainPathR15` を取る）
      - ✅ [qn-dom-f](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qn-dom-f/README-ja.md) — qn の場合: `M[n]` の `q` の種の枠での `FrameDomW` を、`o_N(q)` の形から（`s′` の成分の上界なしで）
    - ✅ [c2-kids](std-has-inv/expand-t2-keeps-inv/c2-kids/README-ja.md) — C2 の場合: `M[n]` での `r` の数える子の値（`C2Kids6`）
    - 🟡 [c2-root-rel](std-has-inv/expand-t2-keeps-inv/c2-root-rel/README-ja.md) — C2 の場合: すべての数える子から作る `o(r)` の引数は増えない（`T2C2RootRel4`）
    - 🟡 [sibling-v-le](std-has-inv/expand-t2-keeps-inv/sibling-v-le/README-ja.md) — 隣り合う同じ列の兄弟 `u < w` で `v(w) ≤ v(u)`（`HSibColV3`）
      - 🟡 [step-mono](std-has-inv/expand-t2-keeps-inv/sibling-v-le/step-mono/README-ja.md) — 展開の歩で、最後の列より前の値は増えない: `i < x` で `v_N(i) ≤ v_M(i)`（`StepMonoV3`）
      - 🟡 [pair-before-copies](std-has-inv/expand-t2-keeps-inv/sibling-v-le/pair-before-copies/README-ja.md) — `P_0(x) ≠ P_1(x)` である型 `t = 1` の歩で、`M[n]` の写しより前の兄弟の組について `v_N(w) ≤ v_M(w)`（`StepMonoSib1N`）
      - 🟡 [pair-in-copies](std-has-inv/expand-t2-keeps-inv/sibling-v-le/pair-in-copies/README-ja.md) — 型 `t = 1` の歩で、`M[n]` の写しに届く兄弟の組について `v_N(w) ≤ v_N(u)`（`SibCopyU1`）
    - 🟡 [t2-copy-frames](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/README-ja.md) — `M[n]` の写しの枠が成分の条件を満たす
      - 🟡 [fd-shift](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/fd-shift/README-ja.md) — 本当の写しの枠で、`FrameDom` はシフトで保たれる（`FDshAt`）
        - 🚨 [fd-inputs](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/fd-shift/fd-inputs/README-ja.md) — 書き換える写しの枠で、`V` より下の段の、降下の底で吸収される `V′` の加数の成分と、状態か `s` の `B + Ω_s` より上の成分を押さえる `V′` で失われた `V` の成分は、`f(a)` で押さえられる（`FDInWLow`）
      - ✅ [vra-qn-dom](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-qn-dom/README-ja.md) — qn の場合: `r` の段での `s′ = v_N(q)` の成分を、直した `vra` の形で（`T2VRAQNDomN`）
      - 🟡 [vra-seed-c](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/README-ja.md) — C の場合: `M[n]` での `r` の枠が `VSmallRAll` の条件を満たす（`T2VRASeedC`）
        - 🟡 [c1-last-dom](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom/README-ja.md) — C1 の場合: `M[n]` での `q` の枠は `VSmallRAll` の条件を満たす。`X₁` に現れる `qnS` の成分と、`M.take x` での `r` の段から（`C1Lit`、`C1LevT`）
          - ✅ [c1-top-nokid](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom/c1-top-nokid/README-ja.md) — C1 の場合: `M.take x` での `r` の最後の数える子 `c₀` がトップなら、`c₀` は数える子を持たない（`C1TopNoKid`）
          - ✅ [c1-lit-untop](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom/c1-lit-untop/README-ja.md) — `c₀` がトップでない C1 の場合: `M.take x` での `r` の段の `qnS` の成分は、`V` か `X₁` の成分（`C1LitU`）
          - 🟡 [c1-lev-t](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom/c1-lev-t/README-ja.md) — C1 の場合: `M.take x` と `M` での `r` の引数は、`M` で書き換える枠ではいつも続く枠の鎖で作られる（`C1ArgChZ`）。`v(b)` についての欄を除いた鎖と、落とした行列の吸収に帰着した
            - 🚨 [c1-arg-chain](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom/c1-lev-t/c1-arg-chain/README-ja.md) — C1 の場合: `r` の下の枠の鎖が、書き換える枠の欄 `B_M < arg_T(b)` だけで `c₀` から存在する（`C1ArgChZ9`）
            - 🚨 [c1-drop-abs](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom/c1-lev-t/c1-drop-abs/README-ja.md) — C1 の場合: 落とした `M.take x` の吸収が、`D` の `q` 以外の列で成り立つ（`C1AbsW`）
        - 🚨 [c2-last-frame](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c2-last-frame/README-ja.md) — C2 の場合: `M[n]` での `q` の枠が `VSmallRAll` の条件を満たす（`T2VRASeedCLast2`）
      - 🟡 [vra-copy-esc](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-copy-esc/README-ja.md) — 写しの枠で 3 つの上界を外れる成分は、元の列の段にある（`T2VRACopyEsc2`）
        - 🟡 [esc-with-vra](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-copy-esc/esc-with-vra/README-ja.md) — `M[n − 1]` の `VSmallRAll` を仮定に加えた、写しの列の段についての主張（`T2VRACopyEsc4`）
          - 🚨 [copy-levels](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-copy-esc/esc-with-vra/copy-levels/README-ja.md) — 写しの列の段はどれも、元の列の段か、`V` より上の段の像か、`V′` である（`T2VRACopyLev3`）
          - 🟡 [copy-level-vp](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-copy-esc/esc-with-vra/copy-level-vp/README-ja.md) — 守られた写しの列の段 `V′` で、枠は `VSmallRAll` の条件を満たす（`T2VRACopyVp`）
      - ✅ [v-dom](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/v-dom/README-ja.md) — 仮定 `hVD` は要らない: `f(s)` に現れる `V′` の成分は、`FDInW` の第 1 欄 `VDomF` で押さえられる（2026-11-19）
        - ✅ [shifted-tail](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/v-dom/shifted-tail/README-ja.md) — 主張 `NestedKeepLow` は要らない（2026-11-19。v-dom を見よ）
      - 🟡 [kag-prefix](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/kag-prefix/README-ja.md) — 写しの枠で `s − V` の動く位置の成分は押さえられる（`KG2`。`KG3` から）。`KAG2P` の第 1 欄は要らない（2026-11-19）
        - ✅ [root-edge](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/kag-prefix/root-edge/README-ja.md) — 主張 `RootEdgeWC` は要らない（2026-11-19。kag-prefix を見よ）
        - ✅ [root-edge-n2](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/kag-prefix/root-edge-n2/README-ja.md) — すべての写しの枠で `v_P(r) = v_M(r)`。だから `v_P(r) ≠ v_M(r)` の枠での根の辺の主張は成り立つ（`KAEdgeOff`）
        - 🚨 [moving-comps](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/kag-prefix/moving-comps/README-ja.md) — `s − a` の動く位置の成分は押さえられる（`KG3`）
- 🟡 [eval-order-preserving](eval-order-preserving/README-ja.md) — `B < A` ならば `eval(B) < eval(A)`
- 🟡 [eval-surjective](eval-surjective/README-ja.md) — 極限より下の標準形の項は、ある標準形 `B` の `eval(B)` である
  - 🟡 [right-path](eval-surjective/right-path/README-ja.md) — `eval(A)` の右端の道は、最後の列に届く列の道に従う
  - 🟡 [fsd-lower-bound](eval-surjective/fsd-lower-bound/README-ja.md) — 最後の列への道に沿って `fsD(o_A(c), η) ≤ o_{A[n]}(c)`
    - ✅ [lb-engine](eval-surjective/fsd-lower-bound/lb-engine/README-ja.md) — 1 つの枠についての項の補題と、上下の組を鎖に沿って運ぶエンジン
    - 🟡 [lb-t1](eval-surjective/fsd-lower-bound/lb-t1/README-ja.md) — `t = 1` の下界（`HEngPath`）
    - 🟡 [lb-t0](eval-surjective/fsd-lower-bound/lb-t0/README-ja.md) — `t = 0` の下界（`HCntAtG0`・`HCntStep0`）
    - 🟡 [lb-t2](eval-surjective/fsd-lower-bound/lb-t2/README-ja.md) — `t = 2` の、最後の根での下界（`HCntRoot2`）
      - ✅ [engine-on-call-set](eval-surjective/fsd-lower-bound/lb-t2/engine-on-call-set/README-ja.md) — `DepX`・`glueQ` に縛られない、任意の呼び出しの集合についてのエンジン
      - 🟡 [lb-t2-cnt](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-cnt/README-ja.md) — `x` が `q = P_0(x)` の数える子のときの `HCntRoot2`
      - 🟡 [lb-t2-bump](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/README-ja.md) — `x` が `q = P_0(x)` の bump の子のときの `HCntRoot2`
        - 🟡 [bump-qn](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/bump-qn/README-ja.md) — `q` が `r` の最後の数える子のときの、類 bump の `HCntRoot2`（`HCntRoot2BumpQn`）
        - 🟡 [bump-c](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/bump-c/README-ja.md) — `q` が `r` の最後の数える子でないときの、類 bump の `HCntRoot2`（`HCntRoot2BumpC`）
          - 🚨 [c1-rules](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/bump-c/c1-rules/README-ja.md) — 場合 C1: すべての `k` についての関係を持つ、流れの 2 つの枠の規則（`C1RuleCA`・`C1RuleBA`）
          - 🚨 [c2-base](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/bump-c/c2-base/README-ja.md) — 場合 C2: 基 `(o, r)` での関係（`BumpBase SubC2`）
      - 🟡 [lb-t2-upg](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-upg/README-ja.md) — `x − 1` が `x` へ上げるときの `HCntRoot2`
        - 🟡 [fsd-below-shift](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-upg/fsd-below-shift/README-ja.md) — `o_A(r)` の引数 `X` について `fsD(X, k) ≤ σ^k(X₁)`（`UpgARes`）

## ポイント

- 2026-12-11 20 時の状態。19 時 30 分から新しい最上位の定理はない: `SubCopy` から欄 `topped` を外した（そこから出る、`SubCopy.topped_eq`）。新しいファイル `V3SibSeq.lean` で、等しい bump の部分木から欄 `upg` と `isUpg` だけを仮定して `SubCopy` が出ることを示した（`subCopy_of_block`。全体のビルドは緑、1,685 ジョブ）。[c2-chain-path](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/c2-q-frame/c2-chain-path/README-ja.md) の測定で、写しは C2 の枠でだけ成り立つこと、道の候補（兄弟の部分木は減らない。前件のもとで最後の 2 つの数える子の部分木は `r` でも `c₀` でも等しい）が分かった。19 時 30 分の状態: 最上位の定理は `translation_order_res93` と `translation_surj_res103`（`V3SubCopy.lean`）: 下の `res89`・`res99` と同じで、C2 の葉を `C2ChainPathR19` にしたもの。その道は `r` と `c₀` を持ち、`hiSame` の代わりに欄 `hiPar`（`a = c₀`、`P_1(b) = P_1(d) = r`、`CL(d) ≠ []`）を、`RootHiSame` の代わりに形 `RootHiCopy`（`col(d) = col(c₀)`、行 2 が 0 でない、`d` と `c₀` の bump の部分木が写し）を求める。全体のビルドは緑（1,684 ジョブ）。その前: `translation_order_res92` と `translation_surj_res102`（`V3C2RootBW.lean`、`RootHiBW`: `bumpW(d) = bumpW(c₀)`）。その前: `translation_order_res91` と `translation_surj_res101`（`V3C2HiPar.lean`、`RootHiSame` つき）。その前: `translation_order_res90` と `translation_surj_res100`（`V3C2HiShape.lean`、欄 `hiShape`: `col(d) = col(b)`、`upg(b) = a`、`CL(d) ≠ []`）。その前: `translation_order_res89` と `translation_surj_res99`（`V3C1ArgZ9.lean`）: C1 の葉は、書き換える最初の枠のあとの `c₀` からの鎖で欄 `B_M < arg_T(b)` だけを求める `C1ArgChZ9`（段の欄は証明した、`lev_field_Z9`）と `C1AbsW`。全体のビルドは緑（1,680 ジョブ）。その前: `translation_order_res88`・`translation_surj_res98`（`V3C1ArgZ8.lean`、段の欄は `b` が `b + 1` に昇格し `v(b + 1)` が `D` にあるところだけ）、 `translation_order_res87`・`translation_surj_res97`（`V3C1ArgZ7.lean`、段の欄は行 2 が `0` で `b` が昇格するところだけ）、 `translation_order_res86`・`translation_surj_res96`（`V3C1ArgZ6.lean`、段の欄は行 2 が `0` のときだけ）、そして `translation_order_res85` と `translation_surj_res95`（`V3C1ArgZ5.lean`）: C1 の葉は、書き換える最初の枠のあとの `c₀` からの鎖 `ArgChZ4`（最初の枠では段の欄が成り立つ: `r` の子はどれも `P_1 = r`、`c1_par1_child`。段の欄は `v_T(b) = v_M(b)` も許す）を求める `C1ArgChZ5` と `C1AbsW`。全体のビルドは緑（1,676 ジョブ）。その前: `translation_order_res84` と `translation_surj_res94`（`V3C1ArgZ4.lean`）: C1 の葉は、`C1ArgChZ` から `v(b)` についての欄を除き段の欄を `P_1(b)` に狭めた鎖 `C1ArgChZ4`（`c = P_1(b)` か、`b` の行 2 が `0` で `P_1(b) = r`。値は `c1_upg_target`・`c1_child_col`・`HSibColV3` と、鎖に沿って `v` が減らないことから出る）と `C1AbsW`。全体のビルドは緑（1,675 ジョブ）。その前: `translation_order_res83` と `translation_surj_res93`（`V3C1Strong.lean`）: C1 の葉は、`C1ArgChZ` から `v(b)` についての欄を除いた鎖 `C1ArgChZ2` と、落とした `M.take x` の `D = DepS M {v(q)}` の `q` 以外の列での吸収 `C1AbsW`（[c1-lev-t](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom/c1-lev-t/README-ja.md) を参照）。`v(b)` についての欄は `c1_drop_strong` から出る: C1 の行列を落とすのは強い（すべての列 `i < x` で `v_T(i) ⊴ v_M(i)`、`o_T(i) ⊴ o_M(i)`）。`v(q)` の閉包に `deps_lhd_gen` を当てて示す。全体のビルドは緑（1,674 ジョブ）。その前: 最上位の定理は `translation_order_res82` と `translation_surj_res92`（`V3C1ArgZ.lean`）: C1 の葉は、`M` で書き換える枠ではいつも続く `r` の下の枠の鎖 `C1ArgChZ`（[c1-lev-t](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom/c1-lev-t/README-ja.md) を参照）。途中は `translation_order_res81`・`translation_surj_res91`（`V3C1ArgY3.lean`、葉 `C1ArgChY3`）と `translation_order_res73`〜`res79`・`translation_surj_res83`〜`res89`（`V3C1LevX.lean`・`V3C1X1Lhd.lean`・`V3C1ArgCh.lean`・`V3C1ArgW.lean`・`V3C1ArgM.lean`・`V3C1ArgY.lean`）。`translation_order_res80`・`translation_surj_res90`（`V3C1ArgY2.lean`）は偽の `C1ArgChY2` を取るので使わない。全体のビルドは緑（1,673 ジョブ）。その前は最上位の定理 `translation_order_res72` と `translation_surj_res82`（`V3C2Tgt.lean`）: `res71`・`res81` で `C2ChainPathR14` を `C2ChainPathR15` に替えたもの（欄 `tgt` は証明した: `hC2PathR14_of_R15`）。全体のビルドは緑（1,664 ジョブ）。その前は `translation_order_res71` と `translation_surj_res81`（`V3C1LevA.lean`）: `res69`・`res79` で `C1LevTM` を `C1AncRwY` に替えたもの（`c1LevTM_of_ancY`。`r` の行 0 の祖先での `M.take x` の枠は `anc_frame_take`、添字が同じことは `c1AncRwV_of_Y`）。全体のビルドは緑（1,663 ジョブ）。その前（同じ日）は `translation_order_res70` と `translation_surj_res80` で、`C1AncRwV`（その枠で `M` で書き換えるなら `M.take x` でも書き換える）を取った。その前は `translation_order_res69` と `translation_surj_res79`（`V3C1LevM.lean`）: `res68`・`res78` で `C1LevT` を `C1LevTM` に替えたもの（`c1LevT_of_M`）。全体のビルドは緑（1,662 ジョブ）。その前は `translation_order_res68` と `translation_surj_res78`（`V3C1Jump.lean`）: `res43`・`res53` に `C1LitU` の証明（`c1LitU_jump`、`hLU_holds`）と、`BumpOnly` を証明した（`hBO_holds`）`C2ChainPathR14` からの C2 の入力を入れたもの。全体のビルドは緑（1,661 ジョブ）。`res47`〜`res67` と `res57`〜`res77` は偽の `C1UntopPath`（`hP`）か `C1UntopLinks`（`hPL`）を取り（`V3C1LinksCex.lean`）、使わない。その前: `translation_order_res66` と `translation_surj_res76`（`V3C2BumpOnlyStd.lean`）: `res65`・`res75` で `BumpOnly` を証明したもの。その前: 最上位の定理は `translation_order_res65` と `translation_surj_res75`（`V3C2Take.lean`）: `res64`・`res74` に `C2ChainPathR14` と新しい仮定 `hBO`（`BumpOnly`、葉 `bump-only`。`hC2PathR13_of_R14`）。その前: `translation_order_res64` と `translation_surj_res74`（`V3C2Take.lean`）: `res63`・`res73` に `C2ChainPathR13`（`hC2PathR12_of_R13`: topped の場合は `SibSingleW` だけ。`block_kid_single`）。その前: `translation_order_res63` と `translation_surj_res73`: `res62`・`res72` に `C2ChainPathR12`（`hC2PathR11_of_R12`: topped の場合は `SibSingle` だけ）。その前: `translation_order_res62` と `translation_surj_res72`（`V3C2AccHi.lean`）: `res47`・`res57` に `C2ChainPathR11`（`hCutB_of_R11`: `AccLePHi` を形の事実 `hiSame`・`RootHiSame` から）。その前: `translation_order_res61` と `translation_surj_res71`（`V3C2Sib.lean`）: `res47`・`res57` の `hVF21` と `hC2R4` を `C2ChainPathR10` に替えたもの（`hCutB_of_R10`、`hVF21_of_R10`）。全体ビルドは緑（`V3C2Take.lean` を含めて 1657 jobs）。`res48`〜`res70` は `C2ChainShape` かその言い直しを取り、それらは偽（兄弟の鎖）なので使わない。その前: `translation_order_res60` と `translation_surj_res70`（`V3C2BumpOne.lean`）: `res59`・`res69` の `C2ChainPathR8` を道の形 `C2ChainPathR9`（数える段だけ、または `BumpOne`）に替えたもの（`hC2PathR8_of_R9`: 1 本の bump の段で bump の値の欄を証明した）。その前: `translation_order_res59` と `translation_surj_res69`（`V3C2AccLe.lean`）: `res58`・`res68`（`V3C2RightEnd.lean`、`RightEnd` を右端の切り取りと `tgt` から）の `AccLeP` を `AccLePHi` に替えたもの（`hC2PathR7_of_R8`）。その前: `translation_order_res57` と `translation_surj_res67`（`V3C2StepCore.lean`）。`res53` からの鎖: `res54`・`res64`（`V3C2Earlier.lean`、数える段の `earlier` を証明）、`res55`・`res65`（`V3C2BumpList.lean`、bump の欄のリストの構造を証明）、`res56`・`res66`（`V3C2StepSide.lean`、一歩の易しい場合を証明し、残りは `StepCore`）、`res57`・`res67`（`V3C2StepCore.lean`、`StepCore` を `RightEnd` と `AccLeP` から）。その前: `translation_order_res53` と `translation_surj_res63`（`V3C2Level.lean`）: `res52`・`res62` の `C2ChainPathR` を `C2ChainPathR2` に替えたもの（`hC2PathR_of_R2`: 数える段の高さ `s′ ≤ v_M(a)` を証明した）。その前: `translation_order_res52` と `translation_surj_res62`（`V3C2PathSide.lean`）: `res47`・`res57` の `hVF21` と `hC2R4` を `C2ChainPathR`（道の導出の段に置いた側の条件）に替えたもの（`hCutB_of_pathR`）。`res48`〜`res51`（`V3C2ChainAsm.lean`、`V3TopNoVF.lean`、`V3C2RootSide.lean`、`V3C2CountSide.lean`）は偽の `C2ChainSides` かそれを狭めたものを取るので使わない。その前: `translation_order_res49` と `translation_surj_res59`（`V3TopNoVF.lean`）: `res48`・`res58` から `hVF21` を外したもの（`hVF21_of_chain`）。その前: `translation_order_res48` と `translation_surj_res58`（`V3C2ChainAsm.lean`）: `res47`・`res57` の `hC2R4` を `C2ChainShape` と `C2ChainSides` に替えたもの（`hCutB_of_chain`）。その前: `translation_order_res47` と `translation_surj_res57`（`V3InvK.lean`）: `res46`・`res56` の `C1UntopPath2` を `C1UntopPath` に替えたもの（`c1UntopPath2_of`。`rowK_std`・`rowJ_std` から）。その前: `translation_order_res46` と `translation_surj_res56`（`V3C1KeepBot2.lean`）: `res45`・`res55`（`V3C1KeepBot.lean`）の `C1UntopPath` と `C1KeepBot` を `C1UntopPath2` に替えたもの（`c1KeepBot_of`）。その前: `translation_order_res44` と `translation_surj_res54`（`V3C1Keep.lean`）: `res43`・`res53` の `C1LitU` を `C1UntopPath` と `C1Keep` に替えたもの（`c1LitU_of_keep`）。その前: `translation_order_res43` と `translation_surj_res53`（`V3TopC1LU.lean`）: `res40`・`res50` で `C1TopNoKid` を証明で埋めたもの（`c1TopNoKid_holds`）。`translation_order_res41`・`translation_surj_res51` と `res42`・`res52`（`V3TopC1U.lean`、`V3C1NoKid.lean`）は偽の `C1UntopShape` を取るので使わない。その前: `translation_order_res40` と `translation_surj_res50`（`V3TopFDLow.lean`）: `res39`・`res49` の `T2CopyK FDInW` を `T2CopyK FDInWLow` に替えたもの（`hInW_of_low`）。その前: `translation_order_res39` と `translation_surj_res49`（`V3TopC1.lean`）: `res38`・`res48` の `hSC` を `C1TopNoKid`・`C1LitU`・`C1LevT`・`T2VRASeedCLast2` に替えたもの（`hSC_res_c1`）。その前: `translation_order_res38` と `translation_surj_res48`（`V3TopKA.lean`）: `res37`・`res47` の `T2VRAK KAG2P` を `T2VRAK KG3` に替えたもの（写しの運び `qVRAshK_KVW` は `FDInW` と `KG2` だけを読む）。その前: `translation_order_res37` と `translation_surj_res47`（`V3TopVF.lean`）: `res36`・`res46` から `hVD` を除いたもの（写しの運び `qVRAshK_KVF` が `FDInW` の `VDomF` を読む）。その前: `translation_order_res36` と `translation_surj_res46`（`V3TopFDW.lean`）: `res35`・`res45` の `hFD` を `T2CopyK FDInW` に替えたもの（`hFD_resW`）。その前: `translation_order_res35` と `translation_surj_res45`（`V3TopNested.lean`。`V3TopQR.lean` の `res33`・`res43` の `hVD` を `VDomTailN` に（`res34`・`res44`）、さらに `VDomNested` に狭めたもの）。
  名前空間は `Ytosk.V3Main.SeedPF`。これらは `translation_order_res30`（`V3KAG2Prefix.lean`）と
  `translation_surj_res40`（`V3LbT2Asm.lean`。`V3LBT0B.lean` の `translation_surj_res39` を置き換えた）から、仮定
  `T2VRAQNDom` を除き（`res31`・`res41`、`V3TopQNN.lean`）、種の束 `SeedVFResV3R21` を `SeedVFResV3R22`（欄
  `qnDomF` なし。`res32`・`res42`、`V3TopQNF.lean`）に替え、さらに `SeedVFResV3R22Q`（欄 `pf.qr` なし）にして、仮定
  `hK6`（`C2Kids6`、定理である）を除いたもの。全体のビルドは通っていて（1616 jobs）、`sorry` はなく、公理は `propext`・
  `Classical.choice`・`Quot.sound`。`Inv3V3` は直した不変条件（`## 計画` のステップ 1）。
- **最上位の定理の仮定で、偽と分かっているものはない**（2026-11-17 から。2026-11-20 に入れた `res47`〜`res67` の仮定 `hP` は 2026-12-11 に偽と分かり、`res68`〜`res74`・`res78`〜`res84` はそれを取らない。`res39`〜`res68` の C1 の葉 `C1LevT`（2026-12-11 までの形）、その形 `C1LevTM`（`res69`・`res79`）と `C1AncRwV`・`C1AncRwY`（`res70`〜`res72`・`res80`〜`res82`）は 2026-12-11 に偽と分かった（15 列の標準形、[c1-lev-t](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom/c1-lev-t/README-ja.md)）。`C1LevT` と `C1LevTM` は選択肢 `C1DomAt` を足して書き直したので、`res39`〜`res69` はいま書き直した形を取り、`res73`〜`res79`・`res83`〜`res89` は `C1AncRwY` を取らない。`translation_order_res80`・`translation_surj_res90` の `C1ArgChY2` は同じ日に偽と分かり、`translation_order_res81`・`translation_surj_res91`・`translation_order_res82`・`translation_surj_res92` はそれを取らない。`translation_order_res83`・`translation_surj_res93`・`translation_order_res84`・`translation_surj_res94`・`translation_order_res85`・`translation_surj_res95`・`translation_order_res86`・`translation_surj_res96`・`translation_order_res87`・`translation_surj_res97`・`translation_order_res88`・`translation_surj_res98`・`translation_order_res89`・`translation_surj_res99` も取らない）。接いだ標準形で偽だった 3 つはなくなった:
  `T2VRAQNDom` と欄 `qnDomF` は直した形で証明し、`hVD` は `VDomN` に言い直した。前の、矛盾を示す証明
  `res30_hyps_false` は前の `Inv3V3` についてのもので、直したときに消した。残りは計画のステップ 3 で接いだ族で
  測る。
- 2 つの定理の仮定は、「順序保存の残り」16 個（`std-has-inv` の下。`SeedVFResV3R21` は 3 つのディレクトリに
  分けてある）と、`HCntRoot2`（`eval-surjective/fsd-lower-bound/lb-t2`）である。2026-11-15 のワークフローが、
  その多くを Lean で今のツリーの狭い葉に帰着した（新しいファイル `Ytosk/lean/Ytosk/V3A<Tag>*.lean` 153 個、
  名前空間 `Ytosk.A<Tag>`）。いくつかのエージェントは、自分の定理が古い仮定の代わりに最上位の定理に入ることを
  下書きで確かめた。これらの帰着を使った新しい最上位の定理は、まだ組み立てていない。
- 順序保存と全射は、どちらも `std-has-inv` に依存する。順序保存にはほかに何も要らない。
  全射には、加えて `lb-t2` だけが要る。
- どこを、どの順に進めるか: 上の `## 計画` を見る。
- 作業の決まり。どれも、実際にした誤りから来ている。
  - Lean で証明する前に、主張を集合で測る。全数検査は、走らせる前に規模を数える。
  - 項についての主張は、Lean の前に総当たりで試す。項の大きさ 8〜9 も含める。和での吸収はそこから起きる。
    大きさ 6 まで成り立っていた主張が 3 つ偽だった。
  - 基本の集合で成り立つ主張が、伸ばした形（1 列足したもの、形を接いだもの、特別な族の展開）で破れることがある。
    残りは、すべての集合で測る。
  - 残りを帰納法で運ぶ前に、それを使う場所を読む。弱い形で足りることがある。
  - 項の「すべての分解」について述べた定義は、満たせなくなりやすい。退化した分解を測る。
  - 確かめていない主張を事実として書かない。どう確かめたか（どの集合で測ったか、どの Lean の定理で証明したか）を書く。
- コマンド（`<repo>` はリポジトリのルートの絶対パス）。
  - 1 ファイルの確認: `LEANMAN_TIMEOUT=900 leanman check --backend lean -C <repo>/Ytosk/lean <repo>/Ytosk/lean/Ytosk/<File>.lean`。
    ファイルを相対パスで渡すと失敗する。
  - 全体のビルド: `env --chdir=<repo>/Ytosk/lean nice -n 5 leanman build`。新しいファイルは、
    それを import するファイルを確認する前に、ビルドしておく必要がある。
  - `lake`・`lean` を直接走らせない。
  - 新しい Lean のファイル: `Ytosk/lean/lakefile.toml` の roots の最後に root を足す。ほかの root には触らない。
  - 測定: `nice -n 15` で、同時に 6 プロセスまで。

## 記法

- `M`: 標準形の行列（`Std M`: SRO から展開で届く）。`x`: 最後の列。`t`: `x` の 0 でない成分がある最も下の行
  （0・1・2。歩の型）。`r = P_t(x)`: 悪い根。`L = x − r`。`q = P_0(x)`。`P_j(i)`: 列 `i` の行 `j` での親。
- `M[n]`: 展開（Lean の `expand M n`。`n` は悪い部分の写しの個数）。`M[0]`・`M[1]` は `M` の接頭辞。
  `n ≥ 2` では悪い部分の写しが足される。`N = M[n]`。
- `o(i)`・`v(i)`: 列 `i` の Ytosk 氏の値。`ρ`: `M` の付値（`ρ.o i`・`ρ.v i`。`Cons M ρ` は、
  `ρ` が定義の等式を満たすこと）。`σ`: `N` の付値。`o_M`・`o_N`: `M`・`N` での値。
  `eval(M)`: 根の `o` の和（`root M ρ`。`Val M t`）。
- `v(i)`: `i` の行 1 が 0 なら 0。そうでなければ `v(i) = v(P_1(i)) + W`。`W = 1`、
  または、`i` が `k` へ上げる（`upg M i = some k`）なら `W` は `v(k)` の最後の加数、
  または、`i` の行 2 が 1 なら `W = ω^(1 + bump の項)`。
- `o(i) = ψ_{v(i)}(X)`、`X = spArg(v(i), 0, S)`。`S` は、`i` の数える子 `c`（`CL M i`）の `o(c)` の和。
  子は、bump の子である場合と、上げの的で topped である場合を除いて、数える子である。
- `spArg(v, pre, S)` は、`S` の加数を左から右へ、加数 1 つにつき枠 1 つで処理する:
  `step(v, pre, ψ_s(y))` は、`pre < y` かつ `Ω_v < ψ_s(y)`（引き金）なら `H s y`、そうでなければ
  `pre + ψ_s(y)`。`Ω_v` は `ψ_v(0)` のこと。
- `bump M i = (e0(i) + 1, e1(i), 1)`。`e0`・`e1` は行 0・1 の成分。`i` の bump の子は、列がこれである子。
  bump の子は、bump の項 `ω^(その子たちの o の和)` を `v(i)` に与える。
- 呼び出しは `(o, i)` か `(v, i)`。ある列での `o` か `v` の 1 回の評価のこと。
- `b ◁ a`（`Lhd z b a`）: Buchholz 氏の関係（1986、補題 3.4 の前）。`b < a` を導く。
  `fsD a η`: `a` の基本列の、添字 `η` での値。
- `comps u a`: `a` の段 `u` の成分。

## このディレクトリの使い方

- `agents/` はエージェントの作業ディレクトリである。`agents/` の外にあるものは、すべて人間向けの情報である。
  エージェントは、作業の知識（作業の構造、各補題のポイント、測定した事実、うまくいかなかった道）をここに置く。
  人間向けの文書に作業メモを書かない。
- 1 つのディレクトリが 1 つの補題である。ディレクトリの子は、その補題を分けた補題である（子から親が出る）。
  ディレクトリ名は、主張を短く書いた kebab-case（`std-has-inv`・`drop-keeps-inv`）。
  Lean での名前は README に書く。Lean の主張を狭めたり名前を変えたりしても、ディレクトリ名は変えない。
- `agents/` の下の Markdown は、すべての再帰的なサブディレクトリで、`my-github-md-rule` のモード 4
  （英語が主、両方の言語）に従う。`README.md` は英語で主のファイル、`README-ja.md` は日本語で、内容は同じにする。
  Markdown のファイルはすべて、次の行で始める:
  `[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)`。
  README 以外の文書は `<name>.md` と、その翻訳 `<name>-ja.md` で、言語のリンクにはこの名前を使う。
  日本語のファイルからほかのディレクトリへのリンクは、そのディレクトリの `README-ja.md` を指す。
- README は、次の順に書く: ナビゲーションの行、ディレクトリ名、1 行の主張、`状態:`（英語では `Status:`）、
  `## 補題`（主張と、Lean での名前・ファイル）、`## ツリー`（直接の子と印）、
  `## ポイント`（その階層で作業するときに知っておくこと: 方法、測定した事実、見つかった偽の形、
  うまくいかなかった道、材料）。このルートの README には、加えて目的・計画・ツリーの全体・記法・この決まりがある。
- 補題を分けたとき: 分けた補題ごとに子のディレクトリを作り、両方の README を置く。
  親の `## ツリー` に子を載せ、このファイルのツリーの全体にも足す。
- 状態が変わったとき: その補題の README の `状態:`、親の `## ツリー` の印、このファイルのツリーの全体の印を、
  両方の言語で直す。そのあと `python3 agents/check_tree.py` を走らせる。これらの場所が一致しているかを検査する。
- 未証明の補題で作業したとき: `## 計画` の表のその行を、両方の言語で、事実に合わせておく。
  行には、その補題をどこまで試したかの印（🧭・❔・⛔）と、分かっていることを書く。
  試してうまくいかなかった補題は ⛔ にし、うまくいかなかった道はその README の `## ポイント` に書く。
  未証明の葉を分けたとき、閉じたとき、足したときは、行を足すか消す。計画の順番は、`## 計画` に
  あるとおり、変えてよい。`check_tree.py` は、表がツリーの未証明の葉をちょうど載せているかを検査する。
- 補題の作業ファイル（測定のスクリプト、ログ、メモ）は、その補題のディレクトリに置く。
  Lean のソースは `Ytosk/lean/Ytosk/` のままにする。このディレクトリを作る前の材料は `tmp/claude/` と
  `tools/` に残し、README からはリポジトリのルートからのパスで指す。
- ポイントは短く、事実だけを書く。誤りだと分かったポイントは、訂正の注をつけて残さず、消す。
