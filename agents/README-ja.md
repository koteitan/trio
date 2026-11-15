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

## ツリー

印:

- ✅ Lean で証明済みで、その下に未証明の仮定がない。
- 🟡 帰着済み: このツリーの、まだ未証明のほかの補題から Lean で証明済み。その補題は、子か、`## ツリー` の
  「依存」に挙げた補題である。子孫に ⬜ がない 🟡 の補題は、そのディレクトリの中に作業が残っていない。
- ⬜ 未証明。Lean では最上位の定理の仮定になっているか、まだ述べていない。

ツリーの全体（ほかの README は直接の子だけを載せる）:

- ✅ [eval-defined](eval-defined/README-ja.md) — 標準形 `M ≠ SRO` で `eval(M)` が定まる
- 🟡 [std-has-inv](std-has-inv/README-ja.md) — 標準形 `M`（`≠ SRO`、`≠ []`）は値の不変条件 `Inv3V3` を持ち、`eval(M[n]) < eval(M)`
  - ✅ [base-has-inv](std-has-inv/base-has-inv/README-ja.md) — `SRO[n]` は不変条件を持つ
  - ⬜ [frame-holds](std-has-inv/frame-holds/README-ja.md) — 最後の列の枠の欄と葉の条件が、すべての標準形で成り立つ（`HFrameV3`）
  - ⬜ [drop-keeps-inv](std-has-inv/drop-keeps-inv/README-ja.md) — 最後の列を除く補題の入力が、すべての標準形の最後の列で成り立つ（`HDropInputsV3`）
  - 🟡 [expand-t0-keeps-inv](std-has-inv/expand-t0-keeps-inv/README-ja.md) — 型 `t = 0` の展開は不変条件を保ち、値を下げる
    - ⬜ [t0-absorb](std-has-inv/expand-t0-keeps-inv/t0-absorb/README-ja.md) — `t = 0` の吸収の入力（`T0AbsWU`）
    - ⬜ [t0-seeds](std-has-inv/expand-t0-keeps-inv/t0-seeds/README-ja.md) — `g = P_0(r)` のまわりの値は `M[n]` で `◁` の意味で下がる（`T0SeedsN`）
  - 🟡 [expand-t1-keeps-inv](std-has-inv/expand-t1-keeps-inv/README-ja.md) — 型 `t = 1` の展開は不変条件を保ち、値を下げる
    - ⬜ [t1-qr-inputs](std-has-inv/expand-t1-keeps-inv/t1-qr-inputs/README-ja.md) — `t = 1`・`q = r` の局所の入力（`HQRInputsStepV3`）
    - ⬜ [t1-qn-inputs](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/README-ja.md) — `t = 1`・`q ≠ r` の局所の入力（`HQNInputsV3`）
  - 🟡 [expand-t2-keeps-inv](std-has-inv/expand-t2-keeps-inv/README-ja.md) — 型 `t = 2` の展開は不変条件を保ち、値を下げる
    - ⬜ [t2-below](std-has-inv/expand-t2-keeps-inv/t2-below/README-ja.md) — `M[n]` の `x` より前の種の列（`T2BelowAtV3U2`）
    - 🟡 [t2-seed-frames](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/README-ja.md) — すべての `M[n]` での種の列の枠（`SeedVFResV3R21`）
      - ⬜ [qr-no-switch](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qr-no-switch/README-ja.md) — qr の場合: `x` の前の最後の子での引き金は、最後の列を除いても消えない（`QRNoSwitchD`）
      - ⬜ [c2-root-frames](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/README-ja.md) — C2 の場合: すべての `M[n]` で `r` の枠が種の性質を満たす（`SeedFr QPF`・`SeedFr QVF`）
      - ⬜ [qn-dom-f](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qn-dom-f/README-ja.md) — qn の場合: `s′ = v_N(q)` の成分は押さえられる（`T2SeedQNDomF`）
    - ⬜ [c2-kids](std-has-inv/expand-t2-keeps-inv/c2-kids/README-ja.md) — C2 の場合: `M[n]` での `r` の数える子の値（`C2Kids6`）
    - ⬜ [c2-root-rel](std-has-inv/expand-t2-keeps-inv/c2-root-rel/README-ja.md) — C2 の場合: すべての数える子から作る `o(r)` の引数は増えない（`T2C2RootRel4`）
    - ⬜ [sibling-v-le](std-has-inv/expand-t2-keeps-inv/sibling-v-le/README-ja.md) — 隣り合う同じ列の兄弟 `u < w` で `v(w) ≤ v(u)`（`HSibColV3`）
    - 🟡 [t2-copy-frames](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/README-ja.md) — `M[n]` の写しの枠が成分の条件を満たす
      - ⬜ [fd-shift](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/fd-shift/README-ja.md) — 本当の写しの枠で、`FrameDom` はシフトで保たれる（`FDshAt`）
      - ⬜ [vra-qn-dom](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-qn-dom/README-ja.md) — qn の場合: `r` の段での `s′ = v_N(q)` の成分（`T2VRAQNDom`）
      - ⬜ [vra-seed-c](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/README-ja.md) — C の場合: `M[n]` での `r` の枠が `VSmallRAll` の条件を満たす（`T2VRASeedC`）
      - ⬜ [vra-copy-esc](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-copy-esc/README-ja.md) — 写しの枠で 3 つの上界を外れる成分は、元の列の段にある（`T2VRACopyEsc2`）
      - ⬜ [v-dom](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/v-dom/README-ja.md) — 写しの枠で `V′` の成分は押さえられる（`VDomU`）
      - ⬜ [kag-prefix](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/kag-prefix/README-ja.md) — 写しの枠で `a` と `s − V` の成分は押さえられる（`KAG2P`）
- 🟡 [eval-order-preserving](eval-order-preserving/README-ja.md) — `B < A` ならば `eval(B) < eval(A)`
- 🟡 [eval-surjective](eval-surjective/README-ja.md) — 極限より下の標準形の項は、ある標準形 `B` の `eval(B)` である
  - 🟡 [right-path](eval-surjective/right-path/README-ja.md) — `eval(A)` の右端の道は、最後の列に届く列の道に従う
  - 🟡 [fsd-lower-bound](eval-surjective/fsd-lower-bound/README-ja.md) — 最後の列への道に沿って `fsD(o_A(c), η) ≤ o_{A[n]}(c)`
    - ✅ [lb-engine](eval-surjective/fsd-lower-bound/lb-engine/README-ja.md) — 1 つの枠についての項の補題と、上下の組を鎖に沿って運ぶエンジン
    - 🟡 [lb-t1](eval-surjective/fsd-lower-bound/lb-t1/README-ja.md) — `t = 1` の下界（`HEngPath`）
    - 🟡 [lb-t0](eval-surjective/fsd-lower-bound/lb-t0/README-ja.md) — `t = 0` の下界（`HCntAtG0`・`HCntStep0`）
    - ⬜ [lb-t2](eval-surjective/fsd-lower-bound/lb-t2/README-ja.md) — `t = 2` の、最後の根での下界（`HCntRoot2`）
      - ⬜ [engine-on-call-set](eval-surjective/fsd-lower-bound/lb-t2/engine-on-call-set/README-ja.md) — `DepX`・`glueQ` に縛られない、任意の呼び出しの集合についてのエンジン
      - ⬜ [lb-t2-cnt](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-cnt/README-ja.md) — `x` が `q = P_0(x)` の数える子のときの `HCntRoot2`
      - ⬜ [lb-t2-bump](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/README-ja.md) — `x` が `q = P_0(x)` の bump の子のときの `HCntRoot2`
      - ⬜ [lb-t2-upg](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-upg/README-ja.md) — `x − 1` が `x` へ上げるときの `HCntRoot2`

## ポイント

- 2026-11-15 の状態。最上位の定理は `translation_order_res30`（`V3KAG2Prefix.lean`）と
  `translation_surj_res39`（`V3LBT0B.lean`）。名前空間は `Ytosk.V3Main.SeedPF`。全体のビルドは通っていて
  （1455 jobs）、`sorry` はなく、公理は `propext`・`Classical.choice`・`Quot.sound`。
- このツリーの未証明の補題は、この 2 つの定理の仮定とちょうど一致する: 「順序保存の残り」17 個
  （`std-has-inv` の下の ⬜ の葉。そのうち `SeedVFResV3R21` は 3 つのディレクトリに分けてある）と、
  `HCntRoot2`（`eval-surjective/fsd-lower-bound/lb-t2`）。
- 順序保存と全射は、どちらも `std-has-inv` に依存する。順序保存にはほかに何も要らない。
  全射には、加えて `lb-t2` だけが要る。
- どこを進めるか:
  1. `lb-t2`。全射の側の最後の葉。方法（下界のエンジン）は `t = 0`・`t = 1` で使えた。
     `t = 2` は測定が済んでいて、Lean は未着手。
  2. 順序保存の側の核心。3 つの葉で、未解決の型は 2 つ。「最後の葉の値の変化が引き金を切り替えない」
     （`qr-no-switch` と、`c2-kids` の第 2 欄）と、「最後の葉の単調性」（`sibling-v-le`）。
     6 つの道を試して、どれも同じ核心に戻った。始める前に、それらの README の「うまくいかなかった道」を読む。
  3. ほかの順序保存の残りは、測定は済んでいるが、今の形では調べていない。
     いくつかは束で、まず欄を一覧にする必要がある。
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
  うまくいかなかった道、材料）。このルートの README には、加えて目的・ツリーの全体・記法・この決まりがある。
- 補題を分けたとき: 分けた補題ごとに子のディレクトリを作り、両方の README を置く。
  親の `## ツリー` に子を載せ、このファイルのツリーの全体にも足す。
- 状態が変わったとき: その補題の README の `状態:`、親の `## ツリー` の印、このファイルのツリーの全体の印を、
  両方の言語で直す。そのあと `python3 agents/check_tree.py` を走らせる。これらの場所が一致しているかを検査する。
- 補題の作業ファイル（測定のスクリプト、ログ、メモ）は、その補題のディレクトリに置く。
  Lean のソースは `Ytosk/lean/Ytosk/` のままにする。このディレクトリを作る前の材料は `tmp/claude/` と
  `tools/` に残し、README からはリポジトリのルートからのパスで指す。
- ポイントは短く、事実だけを書く。誤りだと分かったポイントは、訂正の注をつけて残さず、消す。
