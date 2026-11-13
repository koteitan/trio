# codex 作業 23（2026-11-14、trio-claude から）

## 目的
全射の葉 `HNoSucc1`（WfCofC3）と `HDiagT1`（WfCofH2）を、1 つの残り `RPType` にまとめる。
- 値 tA の右端の経路（DiagAt・SuccAt と同じ道: 残りの加数 → 引数（0 でなく後続でない）→ 引数が 0 なら添字（0 でなく後続でない））が
  後続の引数で止まるかを `rpSucc` で表す。SuccAt なら止まる、DiagAt なら止まらない（項だけの補題）。
- 実測（tmp/claude/rightpath.py）: t = 1 ではいつも止まらない（5.1 万）、t = 0・2 ではいつも後続の引数で止まる（6.3 万）。

## ファイル
- 新規: /home/koteitan/proofs/trio/Ytosk/lean/Ytosk/V3RPType.lean
- import は `Ytosk.V3SurjLeaves`。namespace は同じ（`Ytosk.V3Main.SeedPF`）。WfCofH2・WfCofC3・FSS の名前は namespace つきで。
- lakefile.toml の roots の最後に "Ytosk.V3RPType" を足してよいです。既存のファイルは変えないでください。

## 書いてほしいもの

1. 経路の関数（形はこのとおりでなくてよい。構造的な再帰で）:
```lean
def rpSucc : T → Bool
  | z => false
  | psi a b c =>
    if c ≠ z then rpSucc c
    else if b ≠ z then (if isSucc b = true then true else rpSucc b)
    else if a ≠ z ∧ isSucc a = false then rpSucc a
    else false
```

2. 項の補題:
```lean
theorem rpSucc_of_succAt {a b t : T} (h : WfCofL1.SuccAt a b t) : rpSucc t = true := by sorry
theorem rpSucc_of_diagAt {a b μ t : T} (h : DiagAt a b μ t) : rpSucc t = false := by sorry
```
   - SuccAt は WfCofL1.lean:85、DiagAt は FSS.lean:211。どちらも帰納法で、構成子ごとに rpSucc の定義を展開する。
   - DiagAt の `here`（psi a b z、b ≠ z、cof b = .big μ）では、isSucc b = false（`not_succ_of_cof_big` が FSS.lean:219 付近で使われている）と、
     補助の補題「cof b = .big μ → rpSucc b = false」が要る。cof の定義（grep `def cof`）で b の形について帰納法:
     大きい cof の項の道は、添字が後続で引数が 0 の点で止まる（後続の引数は通らない）見込み。
     この補助の補題が偽になる形があれば、その項を報告してください。

3. 残りの定義と帰着:
```lean
def RPType : Prop :=
  ∀ A, Std A → A ≠ SRO → A ≠ [] → col A (A.length - 1) ≠ (0, 0, 0) → ∀ tA, Val A tA →
    (rpSucc tA = true ↔ lastTy A ≠ 1)

theorem hNoSucc1_of_RP (h : RPType) : WfCofC3.HNoSucc1 := by sorry
theorem hDiagT1_of_RP (h : RPType) : HDiagT1 := by sorry
```
   - HNoSucc1: lastTy A = 1 なら rpSucc tA = false なので、SuccAt はない（手順 2）。
   - HDiagT1: DiagCase の DiagAt から rpSucc tA = false、よって lastTy A = 1。

4. 最上位: `translation_surj_res30L`（V3SurjLeaves.lean）の `hT : HDiagT1` と `h1 : WfCofC3.HNoSucc1` を `hRP : RPType` 1 つに替えた
   `translation_surj_res30RP`。最後に `#print axioms` を rpSucc_of_succAt、rpSucc_of_diagAt、hNoSucc1_of_RP、hDiagT1_of_RP、translation_surj_res30RP について。

## 確認
- 単体 check と全体ビルドを、どちらも exit 0 にしてください。sorry は残さないでください。
- 通らない手順があれば、その番号と最後のエラーを報告してください。
- 報告は chm でしてください。git は使わないでください。
