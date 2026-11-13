# codex 作業 18（2026-11-13、trio-claude から）

## 目的
残り `HSibColV2`（V3TopT2B.lean: すべての標準形で `SibColU`、V3SibCol.lean）を、
「w の bump の子のどれかが子を持つ」場合だけの残り `HSibColV3` に狭めます。
- 実測（8 集合、SibColU の前件 56 万件）: e2 u = 0 は 0 件。w に bump の子がないのが 35%、w の bump の子がすべて葉が 3.5%、残り 62%。
- 作業 13（V3CanonLeafB.lean）と作業 14（V3DecPUntopB.lean の `untop_bump_capacity` など）の議論の一般化です。
  補助の補題が private なら、新しいファイルに写してかまいません。

## ファイル
- 新規: /home/koteitan/proofs/trio/Ytosk/lean/Ytosk/V3SibColLeaf.lean
- import は `Ytosk.V3SibMerge`。namespace と open は同じです。
- lakefile.toml の roots の最後に "Ytosk.V3SibColLeaf" を足してよいです。既存のファイルは変えないでください。

## 書いてほしいもの

1. 残りの定義:
```lean
def SibColU3 (N : Mat) (τ : Valn) : Prop :=
  ∀ p u w, u ∈ children N p → w ∈ children N p → u < w → (∀ e ∈ children N p, u < e → w ≤ e) →
    col N u = col N w → col N u ≠ bump N p → ¬ (Counted N p u ∧ Counted N p w) →
    (∃ j ∈ children N w, col N j = bump N w ∧ children N j ≠ []) → τ.v w ≤ τ.v u

def HSibColV3 : Prop :=
  ∀ N σ rk, Std N → N ≠ SRO → Cons N σ → Rk N rk → Good3 N σ → SibColU3 N σ
```

2. 証明してほしい定理:
```lean
theorem sibColU_of_3 {N : Mat} {τ : Valn} {rk : Bool → Nat → Nat} (hN : Std N) (hS : N ≠ SRO)
    (hC : Cons N τ) (hR : Rk N rk) (hG : Good3 N τ) (h : SibColU3 N τ) : SibColU N τ := by
  sorry

theorem hSibColV2_of_3 (h : HSibColV3) : HSibColV2 := by
  sorry
```

## 証明の手順（w の bump の子がすべて葉、または bump の子がない場合）
β = bump N u = bump N w（col u = col w）。
1. e1 u = 0 なら τ.v u = τ.v w = z（vRhs）。以下 e1 u ≠ 0。
2. e2 u = 1。e2 u = 0 なら u と w はどちらも数える子になり、仮定に反する:
   col u ≠ bump p は仮定、isUpg なら upg の行き先の e2 ≥ 1（`upg_target_e2`）。e2 ≤ 1 は Z2 など。
3. par N 1 u = par N 1 w（同じ列の兄弟。祖先が同じで e1 が等しい。`par1_of_child` か par1 の仕様から）。
   `canonical_v_le_of_exponents`（V3SibConsumer.lean）で、指数の比較 Ew ≤ Eu に帰着する
   （Eu = sumN (one :: (children N u).map (bumpTerm N τ u))、Ew も同様）。
4. (a) w に bump の子がない: Ew = sumN [one]（`sumN_one_zeros`）≤ Eu（`le_sumN_append`）。`canonHard_of_2`（V3CanonBump.lean）の後半と同じ。
5. (b) w の bump の子 j はすべて葉: Ew = natT (k + 1)（k = w の bump の子の数）。
   - u の bump の子のどれかが子を持つ: その項 omega G（G ≠ z）は natT より大きい（作業 13 の (a)）。
   - u の bump の子がすべて葉（m 個）: S1（u と w は p の隣り合う子、`consec_split` と `S1_std hN`）から k ≤ m
     （作業 14 の `untop_bump_capacity` と同じ: u の子は bump の子が先に並び、その後は列が β より小さい子か終わり）。
     Eu = natT (m + 1) ≥ natT (k + 1) = Ew。
6. w の bump の子のどれかが子を持つ場合は `h`。

## 最上位
- `translation_order_res28`・`translation_surj_res28`: res27（V3SibMerge.lean）の `hSib : HSibColV2` を `hSib3 : HSibColV3` に替え、
  res27 に `hSibColV2_of_3 hSib3` を渡す。
- 最後に `#print axioms` を sibColU_of_3、hSibColV2_of_3、translation_order_res28、translation_surj_res28 について。

## 確認
- 単体 check と全体ビルドを、どちらも exit 0 にしてください。sorry は残さないでください。
- 通らない手順があれば、その番号と最後のエラーを報告してください。
- 報告は chm でしてください。git は使わないでください。
