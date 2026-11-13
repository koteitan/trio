# codex 作業 20（2026-11-13、trio-claude から）

## 目的
残り `KAG2`（V3T2VRAK2.lean）の第 1 欄を、項の補題で示せる場合について証明し、残りを `KAG2P` に狭めます。
- 第 1 欄: ∀ d ∈ comps u a, d ≤ psi (shf V V' a) z z ∨ ∃ d' ∈ comps u (shf V V' a), d ≤ d'
- 試験（tmp/claude/kag2_term.py）: 大きさ 6 までの標準形の項で、次の仮定のもとで例外 0（2774 万組）。仮定がないと偽（例: V = a、V' = ψ_1(0)）。
  - isOT V・V'・a・u・(shf V V' a)、u ≤ V、V ≤ a、V < V'、V' = app V W（V の加数の並びが V' の先頭部分）
- 実測: T2VRAK の枠で V = v_P(r) が V' = v_N(r + L) の先頭部分になるのは 74%（tmp/claude/kag2_prefix.py）。

## ファイル
- 新規: /home/koteitan/proofs/trio/Ytosk/lean/Ytosk/V3KAG2Prefix.lean
- import は `Ytosk.V3C2Kids6`。namespace と open は同じです。
- lakefile.toml の roots の最後に "Ytosk.V3KAG2Prefix" を足してよいです。既存のファイルは変えないでください。

## 書いてほしいもの

1. 項の補題（中心。仮定は必要なら増やしてよいが、増やしたものは報告してください）:
```lean
theorem kag2_first_of_prefix {V V' a u W : T}
    (hV : isOT V = true) (hV' : isOT V' = true) (ha : isOT a = true) (hu : isOT u = true)
    (hf : isOT (shf V V' a) = true) (huV : u ≤ V) (hVa : V ≤ a) (hVV' : V < V') (hW : V' = app V W) :
    ∀ d ∈ comps u a, d ≤ psi (shf V V' a) z z ∨ ∃ d' ∈ comps u (shf V V' a), d ≤ d' := by
  sorry
```
   手がかり:
   - shf V V' a = add V' (sh V V' (sub a V))。comps の分解は `comps_app`（OTLemmas.lean）、`comps_add`（V3BumpDrop.lean）、
     sh の成分は `comps_sh_levA`（V3T2VRAK.lean、u ≤ V で使える）・`comps_sh`（V3Subst.lean）。
   - a の成分 d は、V の部分（a と V の共通の先頭の加数）から来るか、残り sub a V から来るはず。
     V の部分の成分は V' = app V W の成分でもある（comps_app）。sub a V の部分の成分 g には sh V V' g ≥ g が対応する見込み。
   - add で後ろの大きい加数に吸収される場合が難しいはずです。そのときは第 1 の選択肢（d ≤ psi (shf V V' a) z z）を使う見込みです。
   - 項の性質の補題は Python の試験で先に確かめられます（tmp/claude/kag2_term.py を変えて使ってかまいません）。

2. 残りの定義（第 2 欄は KAG2 のまま）:
```lean
def KAG2P (V V' a : T) (Lv : List T) (cv u : T) : Prop :=
  ((¬ (isOT V = true ∧ isOT V' = true ∧ isOT a = true ∧ isOT u = true ∧ isOT (shf V V' a) = true ∧
      u ≤ V ∧ V ≤ a ∧ V < V' ∧ ∃ W, V' = app V W)) →
    ∀ d ∈ comps u a, d ≤ psi (shf V V' a) z z ∨ ∃ d' ∈ comps u (shf V V' a), d ≤ d') ∧
  (KAG2 の第 2 欄をそのまま)
```

3. 証明してほしい定理:
```lean
theorem kAG2_of_P {V V' a : T} {Lv : List T} {cv u : T} (h : KAG2P V V' a Lv cv u) : KAG2 V V' a Lv cv u := by
  sorry

theorem t2VRAK_KAG2_of_P {M : Mat} (h : T2VRAK KAG2P M) : T2VRAK KAG2 M := by
  sorry
```

4. 最上位: res29（V3C2Kids6.lean）の `hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M)` を `hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M)` に替えた
   `translation_order_res30`・`translation_surj_res30`。最後に `#print axioms` を kag2_first_of_prefix、kAG2_of_P、res30 の 2 つについて。

## 確認
- 単体 check と全体ビルドを、どちらも exit 0 にしてください。sorry は残さないでください。
- 手順 1 の項の補題が通らないときは、閉じない場合（項の形）と最後のゴールを報告してください。
  仮定を足せば通る場合は、足した仮定を Python で試して（例外 0 なら）足してかまいません。
- 報告は chm でしてください。git は使わないでください。
