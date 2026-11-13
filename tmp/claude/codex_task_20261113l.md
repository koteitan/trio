# codex 作業 21（2026-11-13、trio-claude から）

## 目的
残り `VDomU`（V3T2VRAK3.lean）を、作業 20 と同じ前提（V が V' の先頭部分など）のもとで項の補題で示し、残りを `VDomUP` に狭めます。
- VDomU: ∀ g ∈ comps u V', g ≤ psi (shf V V' a) z z ∨ g ≤ sh V V' (spArg a z (sumN Lv)) ∨ ∃ d ∈ comps u (shf V V' a), g ≤ d
- 試験（tmp/claude/vdomu_term.py）: 第 2 の選択肢（Lv）を使わずに、作業 20 と同じ前提のもとで例外 0
  （大きさ 5 で 9.8 万組。大きさ 6 の結果は tmp/claude/vdomu_term6.log）。前提がないと偽（1.2 万件）。

## ファイル
- 新規: /home/koteitan/proofs/trio/Ytosk/lean/Ytosk/V3VDomUPrefix.lean
- import は作業 20 のファイル `Ytosk.V3KAG2Prefix`。namespace と open は同じです。
- lakefile.toml の roots の最後に "Ytosk.V3VDomUPrefix" を足してよいです。既存のファイルは変えないでください。

## 書いてほしいもの

1. 項の補題（作業 20 の kag2_first_of_prefix と同じ前提。作業 20 で前提を増やした場合はそれに合わせてください）:
```lean
theorem vdomU_of_prefix {V V' a u W : T}
    (hV : isOT V = true) (hV' : isOT V' = true) (ha : isOT a = true) (hu : isOT u = true)
    (hf : isOT (shf V V' a) = true) (huV : u ≤ V) (hVa : V ≤ a) (hVV' : V < V') (hW : V' = app V W) :
    ∀ g ∈ comps u V', g ≤ psi (shf V V' a) z z ∨ ∃ d ∈ comps u (shf V V' a), g ≤ d := by
  sorry
```
   手がかり: shf V V' a = add V' (sh V V' (sub a V))。V' の成分が add で吸収されない限り、comps u (shf V V' a) に残る（`comps_app`・`comps_add`）。
   吸収される場合は、吸収する加数（sh V V' (sub a V) の先頭）が大きいので、第 1 の選択肢で押さえる見込みです。作業 20 の補助がそのまま使えるはずです。

2. 残りの定義:
```lean
def VDomUP (V V' a : T) (Lv : List T) (u : T) : Prop :=
  (¬ (isOT V = true ∧ isOT V' = true ∧ isOT a = true ∧ isOT u = true ∧ isOT (shf V V' a) = true ∧
      u ≤ V ∧ V ≤ a ∧ V < V' ∧ ∃ W, V' = app V W)) → VDomU V V' a Lv u
```

3. 証明してほしい定理:
```lean
theorem vDomU_of_P {V V' a : T} {Lv : List T} {u : T} (h : VDomUP V V' a Lv u) : VDomU V V' a Lv u := by
  sorry

theorem t2VRAK_VDomU_of_P {M : Mat}
    (h : T2VRAK (fun V V' a Lv _ u => VDomUP V V' a Lv u) M) :
    T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M := by
  sorry
```

4. 最上位: res30（作業 20）の `hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M)` を
   `hVDP : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomUP V V' a Lv u) M)` に替えた `translation_order_res31`・`translation_surj_res31`。
   最後に `#print axioms` を vdomU_of_prefix、vDomU_of_P、res31 の 2 つについて。

## 確認
- 単体 check と全体ビルドを、どちらも exit 0 にしてください。sorry は残さないでください。
- 項の補題が通らないときは、閉じない場合（項の形）と最後のゴールを報告してください。
- 報告は chm でしてください。git は使わないでください。
