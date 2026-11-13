# codex 作業 13（2026-11-13、trio-claude から）

## 目的
残り `HCanonHard2`（V3CanonBump.lean）を、「b の bump の子のどれかが子を持つ」場合だけの残り `HCanonHard3` に狭めます。
b の bump の子がすべて葉の場合（実測 257 件中 39 件）は、構造だけで v(b) ≤ v(a) が出ます。

## ファイル
- 新規: /home/koteitan/proofs/trio/Ytosk/lean/Ytosk/V3CanonLeafB.lean
- import は `Ytosk.V3DecPUntopA`。namespace と open は V3DecPUntopA.lean と同じです。
  `CanonHard2` は namespace の外（V3CanonBump.lean）にあるので、名前の前置きは grep で合わせてください。
- lakefile.toml の roots の最後に "Ytosk.V3CanonLeafB" を足してよいです。既存のファイルは変えないでください。

## 書いてほしいもの

1. 残りの定義（`CanonHard2` に 1 つ仮定を足したもの）:
```lean
def CanonHard3 (N : Mat) (τ : Valn) : Prop :=
  ∀ p a b, a ∈ children N p → b ∈ children N p → a < b →
    (∀ e ∈ children N p, a < e → b ≤ e) →
    entry N 1 a = entry N 1 p + 1 → entry N 2 a = 1 → par N 1 a = some p →
    entry N 1 b = entry N 1 p + 1 → entry N 2 b = 1 → par N 1 b = some p →
    upg N (a - 1) = some a → topped N a = true →
    upg N (b - 1) ≠ some b → Counted N p b → children N a ≠ [] →
    (∃ j ∈ children N b, col N j = bump N b) →
    (∃ j ∈ children N b, col N j = bump N b ∧ children N j ≠ []) → τ.v b ≤ τ.v a

def HCanonHard3 : Prop :=
  ∀ N σ rk, Std N → N ≠ SRO → Cons N σ → Rk N rk → Good3 N σ → CanonHard3 N σ
```

2. 証明してほしい定理:
```lean
theorem canonHard2_of_3 {N : Mat} {τ : Valn} {rk : Bool → Nat → Nat} (hN : Std N) (hS : N ≠ SRO)
    (hC : Cons N τ) (hR : Rk N rk) (hG : Good3 N τ) (h : CanonHard3 N τ) : CanonHard2 N τ := by
  sorry

theorem hCanonHard2_of_3 (h : HCanonHard3) : HCanonHard2 := by
  sorry
```

## 証明の手順（葉の場合: b の bump の子 j はすべて children N j = []）
記号: β = bump N a = bump N b（col a = col b。e0 は R0P、e1・e2 は仮定から）。
`canonical_v_le_of_exponents`（V3SibConsumer.lean）で、次を示せば足ります:
Eb := sumN (one :: (children N b).map (bumpTerm N τ b)) ≤ Ea := sumN (one :: (children N a).map (bumpTerm N τ a))。
構造の不変条件は `sInvXJ_std hN hS`（SInvX: R0P・Z1C・SibDec など）と `S1_std hN` から取ってください。

1. a の子はすべて β の列（bump の子）。
   - a は topped なので、最後の子の列は β。
   - a の子 c の列は β 以下: e0 c = e0 a + 1（R0P）、e1 c ≤ e1 a（Z1C、e2 a = 1）、e2 c ≤ 1。
   - SibDec で子の列は減っていくので、どの子の列も最後の子の列 β 以上。よって等しい。
2. Eb は one の有限個の和。b の子 j の bumpTerm は、bump の子なら omega (sumN []) = omega z、そうでなければ z。
   （`one` と `omega z` の関係は定義を grep してください。z の項は sumN で消えるはずです: `sumN_one_zeros` 参照。）
3. Ea = sumN (one :: [ω^{G_1}, …, ω^{G_m}])、m ≥ 1、G_i = sumN ((children N j_i).map τ.o)。
4. 場合分け:
   - (a) a のある子 j_i が子を持つ: G_i ≠ z なので ω^{G_i} は one の有限個の和より大きい。Eb ≤ Ea。
     （有限個の one の和と ω^G の比較の補題を grep してください。足りなければ作ってください。）
   - (b) a の子がすべて葉: Ea = one の (m + 1) 個の和。S1（a と b は p の隣り合う子。`consec_split`、
     使い方は V3CanonLeaf.lean の `canonicalNeed_of_hard`）から k ≤ m（k = b の bump の子の数）:
     subT N a = col a :: [β] × m、subT N b = col b :: [β] × k ++ …（bump の子は SibDec で先に並び、葉なので続く列）。
     k > m なら、m + 1 列目まで等しく、その先で subT N a が尽きるので seqLtB (subT N a) (subT N b) = true となり S1 に反する。
     V3EqSibS1.lean の `subT_second`・`seqLtB_cons_false`・`seqLtB_nil_cons` が使えるはずです。
5. 葉の場合でないときは `h`。

## 最上位
- V3DecPUntopA.lean の res22 と同じ形で、hCanH2 : HCanonHard2 を hCanH3 : HCanonHard3 に替えた
  `translation_order_res23`・`translation_surj_res23` を作ってください（`hCanonHard2_of_3 hCanH3` を渡すだけ）。
- 最後に `#print axioms` を canonHard2_of_3、hCanonHard2_of_3、translation_order_res23、translation_surj_res23 について。

## 確認
- 単体 check と全体ビルドを、どちらも exit 0 にしてください。sorry は残さないでください。
- 手順 4 (a) か (b) が長くなりすぎる（目安 300 行を超える）ときは、その場合を残りの定義の仮定に足して（(b) の場合だけ証明する、など）報告してください。
- 報告は chm でしてください。git は使わないでください。
