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

未証明の補題を、目的まで、どの順に閉じるか。2026-11-15 に、このツリーの README から書いた。
この計画のための新しい測定はしていない。

**順番は変えてよい。** これは判断であって、決まりではない。理由があれば変える: 測定、うまくいかなかった道、
知られていなかった依存、もっと短い道。変えたら、下のステップと表を書き直し、理由をそのステップに書く。

未証明の補題を、どこまで試したか。これは状態の印とは別である。表の補題はすべて 🚨 である。

- 🧭 道が分かっている: Lean の証明はまだないが、測定は済んでいて、その方法は隣の場合で使えた。
- ❔ 未検討: 測定はした。今の形の証明は試していない。難しさは分からない。
- ⛔ 試して、置いてある: 証明を試して、道がうまくいかなかった。難しいので待たせてある。
  うまくいかなかった道は、その README にある。

### ステップ

1. **`lb-t2`**（🧭）: 全射の側だけに属する、ただ 1 つの未証明の補題。
   - 最初にする理由: 方法（下界のエンジン）は `t = 0`・`t = 1` で使えた。`t = 2` の測定は済んでいる。
     順序保存の残りを待たない。`lb-t0`・`lb-t1` と同じく、それらを仮定として使う。
   - 中での順: `lb-t2-cnt`（最も件数が多く、既存の補題に最も近い類）、`engine-on-call-set`、
     `lb-t2-bump`、`lb-t2-upg`（最も件数が少ない類）。類ごとに: 基での具体的な形を測る、
     項の補題の候補を総当たりで試す、項の補題を Lean で証明する、行列の側、エンジン。
   - 早めに決めること: 基での上界を、`t = 2` の順序保存の残りのどの欄が与えるか。まだ特定していない。
   - 終わりの条件: `HCntRoot2` が、全射の最上位の定理の仮定でなくなる。そのあと、順序保存と全射は
     どちらも `std-has-inv` だけを待つ。
2. **❔ の補題を、すべて 1 度ずつ調べる**（`std-has-inv` の葉 16 個）。このステップでは、長い証明の試みはしない。
   - ここでする理由: これらの補題がどれだけ難しいかは分かっていない。調べるのは安く、その結果で
     ステップ 3 の順番が決まる。
   - 補題ごとに: 欄と、各欄を使う場所を一覧にする。今の形を、すべての集合で欄ごとに測る。
     そのあと、結果をその README と表に書く: 道をつけて 🧭、理由をつけて ⛔、または補題を子に分ける。
   - 束から始める。束は、README に欄がいくつも並んでいる補題である: `frame-holds`、`drop-keeps-inv`、
     `t1-qr-inputs`、`t1-qn-inputs`、`t2-below`。
3. **ステップ 2 で 🧭 になった補題を証明する。** 順番の案。ステップ 2 のあとで決め直す:
   - `t = 0`: `t0-seeds`（`o_N(g)`・`v_N(g)`・`v_N(p)` の具体的な形は、`lb-t0` のために Lean で計算してある）、
     次に `t0-absorb`。そのあと `t2-below`。`t0-absorb` と同じ組が入っている。
   - `t = 1`: `t1-qr-inputs`、`t1-qn-inputs`。
   - すべての標準形についての 2 つ: `frame-holds`、`drop-keeps-inv`。展開のすべての歩と下界が使う。
     `drop-keeps-inv` は、核心と同じく、最後の葉の変化が最後の列を除いたときにどう伝わるかについての主張である。
   - `t = 2` は、材料を共有する組で進める: `qn-dom-f` と `vra-qn-dom`。`v-dom` と `kag-prefix`。
     `fd-shift`。`vra-copy-esc`。`vra-seed-c`。C2 の場合（`c2-root-frames`、`c2-root-rel`、
     `c2-kids` の第 1 欄の上げる場合）。
4. **順序保存の側の核心**（⛔）: `qr-no-switch`、`c2-kids` の第 2 欄、`sibling-v-le`。
   - 未解決の型は 2 つ: 「最後の葉の値の変化が引き金を切り替えない」と「最後の葉の単調性」。
     6 つの道を試して、どれも同じ核心に戻った。
   - あとにする理由: 道がうまくいかなかった。ステップ 2・3 が、足りないものを与えるかもしれない。
     特に `drop-keeps-inv`。
   - 取りかかるとき: まず、3 つの README の「うまくいかなかった道」を読む。`qr-no-switch` に候補が 1 つ
     書いてあり、まだ試していない。
   - このステップなしでは、目的に届かない。早めに取りかかる理由: 新しい考えが出た。ステップ 2・3 で、
     ほかの補題も同じ核心に戻ると分かった。道が `Inv3V3` に新しい欄を必要とする
     （新しい欄は、ステップ 3 の補題が証明するべきことを変える）。
5. **目的。** 🚨 がなくなれば、最上位の 2 つの定理に仮定がなくなり、`eval` は順序同型である。

### 未証明の補題

ツリーの未証明の葉のすべて。ステップの順に並べてある。「2 → 3」は、ステップ 2 で調べ、ステップ 3 で証明する
という意味である。

| ステップ | 補題 | 試した度合い | 分かっていること |
|---|---|---|---|
| 1 | [lb-t2-cnt](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-cnt/README-ja.md) | 🧭 | 測定は 4,311 件で、そのすべてで基 `(o, q)` の上下が成り立つ。Lean ではまだ述べていない。次: `o_N(q)` の新しい引数の具体的な形を測り、基の補題を総当たりで試す |
| 1 | [engine-on-call-set](eval-surjective/fsd-lower-bound/lb-t2/engine-on-call-set/README-ja.md) | 🧭 | Lean ではまだ述べていない。ひな形は `lb_engine_gen`。そのまま移る見込みだが、確かめていない |
| 1 | [lb-t2-bump](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/README-ja.md) | 🧭 | 測定は 1,217 件で、そのすべてで基 `(v, q)`・`(o, q)` の上下が成り立つ。基の閉包についての形の補題が要る（`chg_struct` を調べる） |
| 1 | [lb-t2-upg](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-upg/README-ja.md) | 🧭 | 測定は 263 件で、そのすべてで基の上下が成り立つ。最も件数が少ない類で、最後にする |
| 2 → 3 | [t0-seeds](std-has-inv/expand-t0-keeps-inv/t0-seeds/README-ja.md) | ❔ | 86 集合で失敗 0 と測定。ここに出る具体的な形は、`lb-t0` のために Lean で計算してある |
| 2 → 3 | [t0-absorb](std-has-inv/expand-t0-keeps-inv/t0-absorb/README-ja.md) | ❔ | 86 集合で失敗 0 と測定。強い形は偽。同じ組が `t2-below` にもある |
| 2 → 3 | [t2-below](std-has-inv/expand-t2-keeps-inv/t2-below/README-ja.md) | ❔ | 86 集合で失敗 0 と測定。種の列についての 4 組の事実の束 |
| 2 → 3 | [t1-qr-inputs](std-has-inv/expand-t1-keeps-inv/t1-qr-inputs/README-ja.md) | ❔ | 86 集合で失敗 0 と測定。3 欄の束で、欄ごとには調べていない |
| 2 → 3 | [t1-qn-inputs](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/README-ja.md) | ❔ | 86 集合で失敗 0 と測定。7 欄の束で、欄とそれを使う場所はまだ一覧にしていない |
| 2 → 3 | [frame-holds](std-has-inv/frame-holds/README-ja.md) | ❔ | すべての標準形についての主張。今の形では調べていない。測定のスクリプトは以前の形のもの |
| 2 → 3 | [drop-keeps-inv](std-has-inv/drop-keeps-inv/README-ja.md) | ❔ | 5 つの入力。最後の列を除く補題そのものは証明済み。以前の強い形は偽だった。核心と同じ伝わり方についての主張 |
| 2 → 3 | [qn-dom-f](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qn-dom-f/README-ja.md) | ❔ | 失敗 0 と測定。以前の第 1 欄は偽で、反例は展開した集合の `t = 2` の拡張にだけあった |
| 2 → 3 | [vra-qn-dom](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-qn-dom/README-ja.md) | ❔ | 86 集合で失敗 0 と測定。`qn-dom-f` と合わせて `T2SeedQNDom` になる |
| 2 → 3 | [v-dom](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/v-dom/README-ja.md) | ❔ | 86 集合で失敗 0 と測定。項だけの主張は偽（項の大きさ 8〜9）。証明には、行列から来る `V`・`V′`・`a` の関係が要る |
| 2 → 3 | [kag-prefix](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/kag-prefix/README-ja.md) | ❔ | 86 集合で失敗 0 と測定。第 1 欄は先頭部分の場合は証明済み。それ以外では、項だけの主張は偽 |
| 2 → 3 | [fd-shift](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/fd-shift/README-ja.md) | ❔ | 86 集合で失敗 0 と測定。任意の項では偽。見込みの道（`frameDom_of_kind`）が書いてあるが、確かめていない |
| 2 → 3 | [vra-copy-esc](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-copy-esc/README-ja.md) | ❔ | 86 集合で失敗 0 と測定。以前の形を弱めたもの |
| 2 → 3 | [vra-seed-c](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/README-ja.md) | ❔ | 86 集合で失敗 0 と測定。sv の場合の部分は証明済み |
| 2 → 3 | [c2-root-frames](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/README-ja.md) | ❔ | 86 集合で失敗 0 と測定。今の形では調べていない |
| 2 → 3 | [c2-root-rel](std-has-inv/expand-t2-keeps-inv/c2-root-rel/README-ja.md) | ❔ | 86 集合で失敗 0 と測定 |
| 4 | [qr-no-switch](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qr-no-switch/README-ja.md) | ⛔ | 残りは 197 件。いくつかの場合は証明済み。README に、うまくいかなかった道が 5 つある。候補が 1 つ書いてあり、まだ試していない |
| 4 | [c2-kids](std-has-inv/expand-t2-keeps-inv/c2-kids/README-ja.md) | ⛔ | 第 2 欄は `qr-no-switch` と同じ核心で、これだけを別に攻めてはいない。第 1 欄は上げる場合を除いて証明済みで、その場合は調べていない（ステップ 3） |
| 4 | [sibling-v-le](std-has-inv/expand-t2-keeps-inv/sibling-v-le/README-ja.md) | ⛔ | 残りは約 240,000 件。簡単な場合は証明済み。README に、うまくいかなかった道が 3 つある |

## ツリー

印:

- ✅ Lean で証明済みで、その下に未証明の仮定がない。
- 🟡 帰着済み: このツリーの、まだ未証明のほかの補題から Lean で証明済み。その補題は、子か、`## ツリー` の
  「依存」に挙げた補題である。子孫に 🚨 がない 🟡 の補題は、そのディレクトリの中に作業が残っていない。
- 🚨 未証明。Lean では最上位の定理の仮定になっているか、まだ述べていない。

ツリーの全体（ほかの README は直接の子だけを載せる）:

- ✅ [eval-defined](eval-defined/README-ja.md) — 標準形 `M ≠ SRO` で `eval(M)` が定まる
- 🟡 [std-has-inv](std-has-inv/README-ja.md) — 標準形 `M`（`≠ SRO`、`≠ []`）は値の不変条件 `Inv3V3` を持ち、`eval(M[n]) < eval(M)`
  - ✅ [base-has-inv](std-has-inv/base-has-inv/README-ja.md) — `SRO[n]` は不変条件を持つ
  - 🚨 [frame-holds](std-has-inv/frame-holds/README-ja.md) — 最後の列の枠の欄と葉の条件が、すべての標準形で成り立つ（`HFrameV3`）
  - 🚨 [drop-keeps-inv](std-has-inv/drop-keeps-inv/README-ja.md) — 最後の列を除く補題の入力が、すべての標準形の最後の列で成り立つ（`HDropInputsV3`）
  - 🟡 [expand-t0-keeps-inv](std-has-inv/expand-t0-keeps-inv/README-ja.md) — 型 `t = 0` の展開は不変条件を保ち、値を下げる
    - 🚨 [t0-absorb](std-has-inv/expand-t0-keeps-inv/t0-absorb/README-ja.md) — `t = 0` の吸収の入力（`T0AbsWU`）
    - 🚨 [t0-seeds](std-has-inv/expand-t0-keeps-inv/t0-seeds/README-ja.md) — `g = P_0(r)` のまわりの値は `M[n]` で `◁` の意味で下がる（`T0SeedsN`）
  - 🟡 [expand-t1-keeps-inv](std-has-inv/expand-t1-keeps-inv/README-ja.md) — 型 `t = 1` の展開は不変条件を保ち、値を下げる
    - 🚨 [t1-qr-inputs](std-has-inv/expand-t1-keeps-inv/t1-qr-inputs/README-ja.md) — `t = 1`・`q = r` の局所の入力（`HQRInputsStepV3`）
    - 🚨 [t1-qn-inputs](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/README-ja.md) — `t = 1`・`q ≠ r` の局所の入力（`HQNInputsV3`）
  - 🟡 [expand-t2-keeps-inv](std-has-inv/expand-t2-keeps-inv/README-ja.md) — 型 `t = 2` の展開は不変条件を保ち、値を下げる
    - 🚨 [t2-below](std-has-inv/expand-t2-keeps-inv/t2-below/README-ja.md) — `M[n]` の `x` より前の種の列（`T2BelowAtV3U2`）
    - 🟡 [t2-seed-frames](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/README-ja.md) — すべての `M[n]` での種の列の枠（`SeedVFResV3R21`）
      - 🚨 [qr-no-switch](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qr-no-switch/README-ja.md) — qr の場合: `x` の前の最後の子での引き金は、最後の列を除いても消えない（`QRNoSwitchD`）
      - 🚨 [c2-root-frames](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/README-ja.md) — C2 の場合: すべての `M[n]` で `r` の枠が種の性質を満たす（`SeedFr QPF`・`SeedFr QVF`）
      - 🚨 [qn-dom-f](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qn-dom-f/README-ja.md) — qn の場合: `s′ = v_N(q)` の成分は押さえられる（`T2SeedQNDomF`）
    - 🚨 [c2-kids](std-has-inv/expand-t2-keeps-inv/c2-kids/README-ja.md) — C2 の場合: `M[n]` での `r` の数える子の値（`C2Kids6`）
    - 🚨 [c2-root-rel](std-has-inv/expand-t2-keeps-inv/c2-root-rel/README-ja.md) — C2 の場合: すべての数える子から作る `o(r)` の引数は増えない（`T2C2RootRel4`）
    - 🚨 [sibling-v-le](std-has-inv/expand-t2-keeps-inv/sibling-v-le/README-ja.md) — 隣り合う同じ列の兄弟 `u < w` で `v(w) ≤ v(u)`（`HSibColV3`）
    - 🟡 [t2-copy-frames](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/README-ja.md) — `M[n]` の写しの枠が成分の条件を満たす
      - 🚨 [fd-shift](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/fd-shift/README-ja.md) — 本当の写しの枠で、`FrameDom` はシフトで保たれる（`FDshAt`）
      - 🚨 [vra-qn-dom](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-qn-dom/README-ja.md) — qn の場合: `r` の段での `s′ = v_N(q)` の成分（`T2VRAQNDom`）
      - 🚨 [vra-seed-c](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/README-ja.md) — C の場合: `M[n]` での `r` の枠が `VSmallRAll` の条件を満たす（`T2VRASeedC`）
      - 🚨 [vra-copy-esc](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-copy-esc/README-ja.md) — 写しの枠で 3 つの上界を外れる成分は、元の列の段にある（`T2VRACopyEsc2`）
      - 🚨 [v-dom](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/v-dom/README-ja.md) — 写しの枠で `V′` の成分は押さえられる（`VDomU`）
      - 🚨 [kag-prefix](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/kag-prefix/README-ja.md) — 写しの枠で `a` と `s − V` の成分は押さえられる（`KAG2P`）
- 🟡 [eval-order-preserving](eval-order-preserving/README-ja.md) — `B < A` ならば `eval(B) < eval(A)`
- 🟡 [eval-surjective](eval-surjective/README-ja.md) — 極限より下の標準形の項は、ある標準形 `B` の `eval(B)` である
  - 🟡 [right-path](eval-surjective/right-path/README-ja.md) — `eval(A)` の右端の道は、最後の列に届く列の道に従う
  - 🟡 [fsd-lower-bound](eval-surjective/fsd-lower-bound/README-ja.md) — 最後の列への道に沿って `fsD(o_A(c), η) ≤ o_{A[n]}(c)`
    - ✅ [lb-engine](eval-surjective/fsd-lower-bound/lb-engine/README-ja.md) — 1 つの枠についての項の補題と、上下の組を鎖に沿って運ぶエンジン
    - 🟡 [lb-t1](eval-surjective/fsd-lower-bound/lb-t1/README-ja.md) — `t = 1` の下界（`HEngPath`）
    - 🟡 [lb-t0](eval-surjective/fsd-lower-bound/lb-t0/README-ja.md) — `t = 0` の下界（`HCntAtG0`・`HCntStep0`）
    - 🚨 [lb-t2](eval-surjective/fsd-lower-bound/lb-t2/README-ja.md) — `t = 2` の、最後の根での下界（`HCntRoot2`）
      - 🚨 [engine-on-call-set](eval-surjective/fsd-lower-bound/lb-t2/engine-on-call-set/README-ja.md) — `DepX`・`glueQ` に縛られない、任意の呼び出しの集合についてのエンジン
      - 🚨 [lb-t2-cnt](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-cnt/README-ja.md) — `x` が `q = P_0(x)` の数える子のときの `HCntRoot2`
      - 🚨 [lb-t2-bump](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/README-ja.md) — `x` が `q = P_0(x)` の bump の子のときの `HCntRoot2`
      - 🚨 [lb-t2-upg](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-upg/README-ja.md) — `x − 1` が `x` へ上げるときの `HCntRoot2`

## ポイント

- 2026-11-15 の状態。最上位の定理は `translation_order_res30`（`V3KAG2Prefix.lean`）と
  `translation_surj_res39`（`V3LBT0B.lean`）。名前空間は `Ytosk.V3Main.SeedPF`。全体のビルドは通っていて
  （1455 jobs）、`sorry` はなく、公理は `propext`・`Classical.choice`・`Quot.sound`。
- このツリーの未証明の補題は、この 2 つの定理の仮定とちょうど一致する: 「順序保存の残り」17 個
  （`std-has-inv` の下の 🚨 の葉。そのうち `SeedVFResV3R21` は 3 つのディレクトリに分けてある）と、
  `HCntRoot2`（`eval-surjective/fsd-lower-bound/lb-t2`）。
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
