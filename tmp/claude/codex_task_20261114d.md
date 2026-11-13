# codex 作業 25（2026-11-14、trio-claude から）

## 目的
全射の葉 `RPType`（V3RPType.lean）を証明する。値の側の一歩は作業 24（V3RPStep.lean）で済んでいる。残りは
「列の道が最後の列 x に届く」構造の主張と、組み立て。

## 列の道（tmp/claude/colwalk.py・colreach.py）
呼び出し (o, i)・(v, i) の上の一歩:
- (o, i): 数える子があれば最後の数える子 e の (o, e)。なければ (v, i)。
- (v, i): e1 = 0 なら止まる。e2 = 0: upg なしなら止まる、upg k なら (v, k)。
  e2 ≠ 0: bump の子がなければ止まる。最後の bump の子 j に子がなければ止まる。あれば j の最後の子 k の (o, k)。

## 測定
- ColReach(i)（i の部分木の最後の列を z とすると、(o, i) からの道は部分木を出る前に (v, z) に届く。z が親 p の bump の子なら (v, p) で止まる）は
  すべての列で成立（130 万件）。
- 数える子 e の直後の兄弟 e′ が数えない bump でない子なら、upg(e の部分木の最後の列) = e′（4.4 万件）。
  これは UAT（V3Take.lean:30: upg i = c、c ≠ i + 1 なら c は topped でない）から出る:
  e′ は isUpg かつ topped なので、上げる列 i は i + 1 = e′、つまり i = e′ − 1 = e の部分木の最後の列。

## 証明の筋
1. 構造（値を使わない。sInv_std の R0P・SibDec・Z1C・UAT・BumpE2 などを使う）:
   - 数える子のうしろの子は、数えない bump でない子だけ（bump の子は SibDec と Z1C で前に並ぶ。作業 13 の all-bump の議論）。
   - topped な列の子はすべて bump の子。upg の行き先は e2 ≠ 0（`upg_target_e2`）。
   - ColReach(i) を部分木の大きさ（z − i）の強い帰納法で:
     - 数える子あり: 最後の数える子 e で帰納法 → (v, z_e)。うしろに数えない兄弟 e′ があれば upg z_e = e′ で (v, e′)、
       e′ は topped で e2 = 1、最後の子 j（bump）の最後の子 k で帰納法（j に子がなければ止まり、z = j は bump の子）。兄弟が続く限り繰り返す。
     - 数える子なし: (v, i) から。e2 = 0 なら bump の子はない（BumpE2）ので、子はすべて数えない topped な子で、最初の子 i + 1 は upg i = i + 1（UAT と同じ議論）。
       e2 ≠ 0 なら最後の bump の子から入り、うしろの兄弟は上と同じ鎖。
2. 値（作業 24 の補題）: 道の一歩ごとに rpSucc が保たれる（o の一歩は `if ρ.o e = one then true else …` の形。ρ.o e = one は e1 e = 0 の列で、
   最後の列 x の t = 0 でだけ起きる見込み。そうでない場所で起きるなら、その場合も道の型が合うように扱う）。
3. 組み立て: tA = 根の o の和で、rpSucc tA = rpSucc (ρ.o Rt)（Rt は最後の根、和の最後の加数。HRootSP の代わりに、和の最後の加数の補題で）。
   Rt の部分木の最後の列は x（x の祖先）。ColReach Rt と 2 で rpSucc (ρ.o Rt) を x での止まり方に帰着し、作業 24 の `rp_last_type0/1/2` で
   rpSucc tA = true ⟺ lastTy A ≠ 1。

## ファイル
- 新規: /home/koteitan/proofs/trio/Ytosk/lean/Ytosk/V3RPReach.lean（構造）と V3RPProof.lean（組み立て）。分けなくてもよい。
- import は `Ytosk.V3RPStep`。namespace 同じ。lakefile の roots に足してよい。既存のファイルは変えない。

## 書いてほしいもの
- 列の道の定義（帰納的な一歩の関係と、その反射推移閉包など、形は任せる）、ColReach、`theorem rpType_holds : RPType`。
- 最上位: `translation_surj_res30RP`（V3RPType.lean）から `hRP` を外した `translation_surj_res31`（全射の葉は 8 個）。
- 最後に #print axioms を rpType_holds と translation_surj_res31 について。

## 確認
- 単体 check と全体ビルドを、どちらも exit 0。sorry なし。
- 大きな作業なので、途中で区切ってよい: ColReach だけ、または組み立てだけが通った段階で、その状態（通った補題と残り）を報告してください。
  閉じない場合は、その場合の形と最後のゴールを報告。仮定を足して進めた場合は、足した仮定を報告。
- 報告は chm で。git は使わない。
