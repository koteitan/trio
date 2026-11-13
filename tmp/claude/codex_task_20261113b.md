# codex 作業 11（2026-11-13、trio-claude から）

## 目的
残り `QRNoSwitchB`（V3QRNoSwitchB.lean）を、第 1 成分だけの残り `QRNoSwitchC` に狭めます。
作業 10 の `qrNoSwitch_of_B` で B' = z を使っているのは「y ≠ z」を出すところだけです。
y ≠ z は `htrig.1 : lt B' y = true` から B' によらず出ます。だから B' ≠ z でも、次の 3 つが同じ手順で出ます。
- y' ≠ z（CL_M(c) ≠ [] → 数える子を T に残す → `o_arg_ne_z`）
- s = s' かつ y' ≤ y（`t2SVc0'_of_dropV3` の結論 `ρ.o c = psi s' yM z ∧ y' ≤ yM`）
- 第 2 成分 `lt (psi V z z) (psi s' y' z) = true`（作業 10 の最後と同じ）

残るのは第 1 成分 `lt B' y' = true` だけです。

## ファイル
- 新規: /home/koteitan/proofs/trio/Ytosk/lean/Ytosk/V3QRNoSwitchC.lean
- import は `Ytosk.V3QRNoSwitchB`。namespace と open は V3QRNoSwitchB.lean と同じです。
- lakefile.toml の roots の最後に "Ytosk.V3QRNoSwitchC" を足してよいです。
- 既存のファイル（V3QRNoSwitchB.lean を含む）は変えないでください。

## 書いてほしいもの

1. 共通部分の補題（作業 10 の証明の 23〜102 行目を、B' = z の仮定なしで切り出したもの）:
```lean
theorem qr_c_facts {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) {r L : Nat} {Lc : List Nat}
    (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r) (hq : par M 0 (r + L) = some r)
    (hCL : CL M r = Lc ++ [r + L]) {τ : Valn} (hτ : Cons (M.take (r + L)) τ)
    {L' : List Nat} {c : Nat} {s y s' y' : T} (hLc : Lc = L' ++ [c])
    (hsy : ρ.o c = psi s y z) (hsy' : τ.o c = psi s' y' z) (hy : y ≠ z) :
    y' ≠ z ∧ s = s' ∧ y' ≤ y := by
  sorry
```
   （仮定の並びは必要なら変えてよいです。使わない仮定は削ってください。）

2. 残りの定義:
```lean
def QRNoSwitchC (M : Mat) (ρ : Valn) (r L : Nat) (Lc : List Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ L' c s y y', Lc = L' ++ [c] → ρ.o c = psi s y z → τ.o c = psi s y' z →
    y' ≠ z → y' ≤ y →
    spArg (ρ.v r) z (sumN (L'.map ρ.o)) ≠ z →
    lt (spArg (ρ.v r) z (sumN (L'.map ρ.o))) y = true → lt (psi (ρ.v r) z z) (psi s y z) = true →
    lt (spArg (ρ.v r) z (sumN (L'.map ρ.o))) y' = true
```

3. 証明してほしい定理（仮定は `qrNoSwitch_of_B` と同じ）:
```lean
theorem qrNoSwitchB_of_C {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) {r L : Nat} {Lc : List Nat}
    (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some r) (hXu : ∀ i, upg M i ≠ some (r + L))
    (hCL : CL M r = Lc ++ [r + L]) (hC : QRNoSwitchC M ρ r L Lc) : QRNoSwitchB M ρ r L Lc := by
  sorry
```
   手順: `intro τ hτ L' c s y s' y' hLc hsy hsy' hB0 htrig`。y ≠ z は htrig.1 から（作業 10 の 23〜26 行目と同じで、`hzero` の書き換えは要りません）。`qr_c_facts` で y' ≠ z、s = s'、y' ≤ y。`subst` で s' を s にしてから、第 1 成分は `hC`、第 2 成分は作業 10 の 104〜114 行目と同じです。

4. 最上位:
   - `SeedPFResV3R13` の qr 欄を `QRNoSwitchC` にした `SeedPFResV3R14` と、`seedPFResV3R13_of`。
   - `SeedVFResV3R16`（pf 欄が `SeedPFResV3R14`）と `seedVFResV3R15_of`。
   - `translation_order_res21`、`translation_surj_res21`。形は V3QRNoSwitchB.lean の res20 と同じです。
   - 最後に `#print axioms` を qrNoSwitchB_of_C、translation_order_res21、translation_surj_res21 について。

## 確認
- 単体 check と全体ビルドを、どちらも exit 0 にしてください。sorry は残さないでください。
- 通らない手順があれば、その番号と最後のエラーを報告してください。
- 報告は chm でしてください。git は使わないでください。
