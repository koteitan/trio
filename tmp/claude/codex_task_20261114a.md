# codex 作業 22（2026-11-14、trio-claude から）

## 目的
全射の最上位 `translation_surj_res30`（V3KAG2Prefix.lean）は `hFS : EvalFSNZ 2` をまるごと仮定している。
11/01 に EvalFSNZ 2 は分解済み（`WfCofC5.surj_of_C5`: Desc3・HGood3・HDiagT1・HEngPath・HRootSP・HDiagLoc・HDiagStep・HCntAtG0・HCntStep0・HNoSucc1・HCntRoot2 から全射）。
このうち Desc3 は res30 の順序保存から出せるので、全射の最上位を「順序保存の残り＋全射の葉」の形に書き直す。

## ファイル
- 新規: /home/koteitan/proofs/trio/Ytosk/lean/Ytosk/V3SurjLeaves.lean
- import は `Ytosk.V3VDomUPrefix` と、`Ytosk.WfCofC5`（surj_of_C5 のあるファイル）。namespace は V3KAG2Prefix.lean と同じ（`Ytosk.V3Main.SeedPF`）。
  WfCofC2・WfCofC3 の名前（HDiagLoc など）は namespace つきで参照してください（surj_of_C5 の文を見てください）。
- lakefile.toml の roots の最後に "Ytosk.V3SurjLeaves" を足してよいです。既存のファイルは変えないでください。

## 書いてほしいもの

1. 順序保存から Desc3:
```lean
theorem desc3_of_order
    (H : ∀ {A B : Mat}, Std A → Std B → A ≠ SRO → B ≠ [] → TRIO.seqlex B A →
      ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA) : Desc3 := by
  sorry
```
   手がかり:
   - Desc3 の定義は V3Top.lean:606。B = expand M n で、`Std.exp n hM`（BMS.lean の帰納的定義）。
   - `TRIO.seqlex (expand M n) M`: 展開で列の辞書式に下がる。V3Order.lean の `reach_of_seqlex` の周りで使っている
     `expand_eq_oper`・`std_stts` と、trio の lean/Seqlex.lean の `olt_ST_iff_seqlex`（olt は展開の推移閉包のはず）から。
     もっと直接の補題があればそれで。
   - expand M n = [] の場合: Val [] z（root の定義）と、M の値が z でないこと（M ≠ [] の標準形の根の値は ψ の形）で処理。
     それが難しければ、その場合を別の補題に切り出して報告してください。

2. 全射の最上位（res30 の変数をそのまま使う section に、全射の葉を足す）:
```lean
theorem translation_surj_res30L
    (hG : HGood3) (hT : HDiagT1) (hE : HEngPath) (hRS : HRootSP)
    (hDL : WfCofC2.HDiagLoc) (hDS : WfCofC2.HDiagStep) (hG0 : HCntAtG0) (hSt : HCntStep0)
    (h1 : WfCofC3.HNoSucc1) (hC : WfCofC3.HCntRoot2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t
```
   証明: `surj_of_C5 (desc3_of_order (fun hA hB hAS hBE hlt => translation_order_res30 … hA hB hAS hBE hlt)) hG hT hE hRS hDL hDS hG0 hSt h1 hC hot hvN hlt`。
   res30 の残りの変数（hDI・hF・…・hAGP）は V3KAG2Prefix.lean の section と同じものを並べてください。

3. 最後に `#print axioms desc3_of_order` と `#print axioms translation_surj_res30L`。

## 確認
- 単体 check と全体ビルドを、どちらも exit 0 にしてください。sorry は残さないでください。
- 通らない手順があれば、その番号と最後のエラーを報告してください。
- 報告は chm でしてください。git は使わないでください。
