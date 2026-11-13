# codex 作業 17（2026-11-13、trio-claude から）

## 目的
2 つの残り `HCanonHard3`（V3CanonLeafB.lean）と `DecPSibM`（V3DecPSibM.lean）を、既存の 1 つの残り
`HSibColV2`（V3TopT2B.lean: すべての標準形で `SibColU`）にまとめます。
- どちらも SibColW（V3SibCol.lean: 隣り合う同じ列の兄弟 u < w で v(w) ≤ v(u)）の特別な場合です。
  SibColU から SibColW へは既存の `sibColW_of_U` で戻れます。
- 実測: 隣り合う同じ列の兄弟で v(w) > v(u) となる例は、86 集合のうち 81 集合（561 万行列）で 0 件。

## ファイル
- 新規: /home/koteitan/proofs/trio/Ytosk/lean/Ytosk/V3SibMerge.lean
- import は `Ytosk.V3DecPSibM`（V3TopT2B が import の連鎖に入っていなければ、それも足してください）。namespace と open は同じです。
- lakefile.toml の roots の最後に "Ytosk.V3SibMerge" を足してよいです。既存のファイルは変えないでください。

## 書いてほしいもの

1. HCanonHard3 を HSibColV2 から:
```lean
theorem hCanonHard3_of_sibCol (h : HSibColV2) : HCanonHard3 := by
  sorry
```
   手順: `sibColW_of_U (sInvXJ_std hN hS).1 hC hG (h N σ rk hN hS hC hR hG)` で SibColW N σ。
   CanonHard3 の a, b は p の隣り合う子（`hnext`）で、col a = col b（e0 は R0P、e1・e2 は仮定）。SibColW を u = a、w = b で使う。

2. DecPSibM を SibColW から:
```lean
theorem decPSibM_of_sibCol {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (h : SibColW M ρ) : DecPSibM M ρ r L q := by
  sorry
```
   手順: c0 ∈ children M r、c0 < q、q ∈ children M r（V3DecPSplit.lean の `decP_of_split` の前半と同じ）。
   「c0 ≤ w ≤ q の r の子 w について ρ.v w ≤ ρ.v c0」を w についての帰納法で示す:
   - w = c0 なら等号。
   - c0 < w なら、w の直前の r の子 w'（c0 ≤ w' < w、間に r の子なし。`next_child`・`consec_split` など）をとる。
     `decPColEqU_holds`（V3DecPUntopA.lean）を (w', w) で使って col M w = col M w'。SibColW で ρ.v w ≤ ρ.v w'、帰納法の仮定とつなぐ。
   - w = q で結論。DecPSibM の最後の仮定（選言）は使いません。

3. 最上位:
   - `SeedPFResV3R19`: `SeedPFResV3R18` から C1ut 欄を除いたもの（qr と C2r だけ）。
   - `seedPFResV3R18_of (hSib : HSibColV2) … (h : SeedPFResV3R19 M ρ) : SeedPFResV3R18 M ρ`。C1ut 欄は
     `decPSibM_of_sibCol … (sibColW_of_U (sInvXJ_std hM hS).1 I.cons I.good (hSib M ρ rk hM hS I.cons I.rank I.good))`。
   - `SeedVFResV3R21`（pf 欄が `SeedPFResV3R19`）と `seedVFResV3R20_of (hSib : HSibColV2) …`。
   - `translation_order_res27`・`translation_surj_res27`: res26 の変数のうち `hCanH3 : HCanonHard3` を `hSib : HSibColV2` に、
     `hVF20` を `hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ)` に替える。res26 に `hCanonHard3_of_sibCol hSib` と
     `(fun M ρ rk C hz h2 => seedVFResV3R20_of hSib C.std C.ne (coreW C.S C.I) C (hVF21 M ρ rk C hz h2))` を渡す。
   - 最後に `#print axioms` を hCanonHard3_of_sibCol、decPSibM_of_sibCol、translation_order_res27、translation_surj_res27 について。

## 確認
- 単体 check と全体ビルドを、どちらも exit 0 にしてください。sorry は残さないでください。
- 通らない手順があれば、その番号と最後のエラーを報告してください。
- 報告は chm でしてください。git は使わないでください。
