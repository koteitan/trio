# codex 作業 12（2026-11-13、trio-claude から）

## 目的
残り `DecPUntop`（V3DecPSplit.lean）を、場合 A を除いた残り `DecPUntopR` に狭めます。
- 場合 A: q が x = r + L より前に子を持たない（children M q の元は x だけ）、かつ c0 と q の間に r の子がない。
- 実測（5 集合の 293 件）: c0 と q はいつも隣り合い、col c0 = col q。q が x より前に子を持たないのは 194 件。

## ファイル
- 新規: /home/koteitan/proofs/trio/Ytosk/lean/Ytosk/V3DecPUntopA.lean
- import は `Ytosk.V3QRNoSwitchC`。namespace と open は V3QRNoSwitchC.lean と同じです。
- lakefile.toml の roots の最後に "Ytosk.V3DecPUntopA" を足してよいです。
- 既存のファイルは変えないでください。

## 書いてほしいもの

1. 列が等しいこと（topped の仮定なし）:
```lean
theorem decPColEqU_holds {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q]) :
    ∀ Lc c0, CL (M.take (r + L)) r = Lc ++ [c0] →
    ∀ w w', w ∈ children M r → w' ∈ children M r → c0 ≤ w → w < w' → w' ≤ q →
      (∀ c ∈ children M r, ¬ (w < c ∧ c < w')) → col M w' = col M w := by
  sorry
```
   V3DecPColEq.lean の `decPColEq_holds` から、`topped (M.take (r + L)) c0 = true` の仮定を除いたものです。
   その証明は、この仮定を使っていないように見えます（topped を使うのは hafter から出る w′ の側だけ）。
   同じ証明を写して、仮定を外してください。外せないときは、使っている行を報告してください。

2. 残りの定義:
```lean
def DecPUntopR (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ Lc c0, CL (M.take (r + L)) r = Lc ++ [c0] →
    topped (M.take (r + L)) c0 = false →
    ((∃ d ∈ children M q, d < r + L) ∨ (∃ w ∈ children M r, c0 < w ∧ w < q)) →
    qnS M ρ r L q < τ.v c0
```

3. 証明してほしい定理（前提は `decP_of_split` と同じ）:
```lean
theorem decPUntop_of_R {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hun : upg M (r + L - 1) = none) (h : DecPUntopR M ρ r L q) : DecPUntop M ρ r L q := by
  sorry
```

## 証明の手順（場合 A: ∀ d ∈ children M q, ¬ d < r + L、かつ c0 と q の間に r の子がない）
x = r + L、T = M.take x と書きます。`decP_of_split`（V3DecPSplit.lean）の前半から次が出ます:
c0 ∈ children M r、c0 < q、q ∈ children M r、par M 0 q = some r、par M 1 c0 = some r、col M x = bump M q（`c_q_facts`）。

1. col M q = col M c0。手順 1 の補題を w = c0、w' = q で使います。
2. q + 1 = x。q < x で、q と x の間の列は q の子孫です（`par0_spec`）。q + 1 < x なら q + 1 は q の子で、場合 A に反します。
3. c0 + 1 は c0 の子で、c0 + 1 < q。c0 は T で topped でないので、T での子を持ちます（`topped` の定義で、children が [] なら true）。その子と c0 の間の列は c0 の子孫なので、c0 + 1 も c0 の子です。
4. S1: c0 と q は r の隣り合う子です。`consec_split`（使い方は V3CanonLeaf.lean の `canonicalNeed_of_hard`）で children M r = l1 ++ c0 :: q :: l2 とし、`S1_std hM` から `seqLtB (subT M c0) (subT M q) = false`。
   - subT M q = [col M q, col M x]（手順 2 と、x が最後の列であることから）。
   - subT M c0 = col M c0 :: col M (c0 + 1) :: …（手順 3 から、e0 (c0+1) > e0 c0）。
   - col M c0 = col M q なので、seqLtB の定義から `colLtB (col M (c0 + 1)) (col M x) = false`。
5. col M (c0 + 1) = bump M c0。
   - col M x = bump M q = bump M c0（手順 1）。
   - col M (c0 + 1) は bump M c0 以下です: e0 は等しい（R0P）、e1 (c0+1) ≤ e1 c0（Z1C。e2 c0 = 1 は col c0 = col q と e2 q ≠ 0 から）、e2 (c0+1) ≤ 1。
   - 手順 4 と合わせて等しい。
6. 値の比較。
   - qnS M ρ r L q = add (ρ.v r) (omega (sumN [one]))（場合 A で filter が空）。
   - τ.v c0 = vRhs (M.take x) τ c0 = sf (add (τ.v r) (omega (sumN (one :: (children T c0).map (bumpTerm T τ c0)))))（e1 c0 ≠ 0、e2 c0 ≠ 0、par T 1 c0 = some r）。τ.v r = ρ.v r は x より前の値の一致の補題を grep してください（decP_of_split や qnS を使う証明で使われているはずです）。
   - bumpTerm T τ c0 (c0 + 1) = omega (…) ≠ z なので、sumN (one :: …) > one。
   - omega と add の単調性で qnS < τ.v c0。`canonical_v_le_of_exponents`（V3SibConsumer.lean）が ≤ の版なので、その証明を参考に < の版を作ってください。
7. 場合 A でないときは `h` を使います。

## 最上位
- `SeedPFResV3R14`（V3QRNoSwitchC.lean）の C1ut 欄を `DecPUntopR` にした `SeedPFResV3R15` と、`seedPFResV3R14_of`。
- `SeedVFResV3R17`（pf 欄が `SeedPFResV3R15`）と `seedVFResV3R16_of`。
- `translation_order_res22`、`translation_surj_res22`。形は V3QRNoSwitchC.lean の res21 と同じです。
- 最後に `#print axioms` を decPUntop_of_R、translation_order_res22、translation_surj_res22 について。

## 確認
- 単体 check と全体ビルドを、どちらも exit 0 にしてください。sorry は残さないでください。
- 通らない手順があれば、その番号と最後のエラーを報告してください。手順 1 だけ通らない場合は、手順 1 を仮定にして残りを進めず、先に報告してください。
- 報告は chm でしてください。git は使わないでください。
