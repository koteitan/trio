# codex 作業 14（2026-11-13、trio-claude から）

## 目的
残り `DecPUntopR`（V3DecPUntopA.lean）を、さらに場合 B を除いた残り `DecPUntopR2` に狭めます。
- 場合 B: c0 と q の間に r の子がなく、q の x より前の子はすべて葉（children M d = []）。
- 実測（10 集合）: DecPUntopR の 227 件では q の x より前の子はすべて bump の子で、そのうち 100 件はすべて葉。
- 作業 12（場合 A、V3DecPUntopA.lean）と作業 13（葉の bump の子、V3CanonLeafB.lean）の議論を組み合わせたものです。
  補助の補題が private なら、新しいファイルに写してかまいません。

## ファイル
- 新規: /home/koteitan/proofs/trio/Ytosk/lean/Ytosk/V3DecPUntopB.lean
- import は `Ytosk.V3CanonLeafB`。namespace と open は同じです。
- lakefile.toml の roots の最後に "Ytosk.V3DecPUntopB" を足してよいです。既存のファイルは変えないでください。

## 書いてほしいもの

1. 残りの定義:
```lean
def DecPUntopR2 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ Lc c0, CL (M.take (r + L)) r = Lc ++ [c0] →
    topped (M.take (r + L)) c0 = false →
    ((∃ d ∈ children M q, d < r + L ∧ children M d ≠ []) ∨ (∃ w ∈ children M r, c0 < w ∧ w < q)) →
    qnS M ρ r L q < τ.v c0
```

2. 証明してほしい定理（前提は `decPUntop_of_R` と同じ）:
```lean
theorem decPUntopR_of_R2 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hun : upg M (r + L - 1) = none) (h : DecPUntopR2 M ρ r L q) : DecPUntopR M ρ r L q := by
  sorry
```

## 証明の手順（場合 B: c0 と q が隣り合い、q の x より前の子 d はすべて children M d = []、かつそういう d が 1 つ以上ある）
x = r + L、T = M.take x、β = bump M q と書きます。作業 12 の証明の前半（c_q_facts、decPColEqU_holds で col c0 = col q など）はそのまま使えます。

1. q の子はすべて列 β（作業 13 の手順 1 と同じ。q の最後の子は x で col x = β、SibDec と Z1C。e2 q = 1）。
2. q の子は q + 1, …, q + n, x = q + n + 1 と続く（n ≥ 1。子はすべて葉なので、間に孫の列はない）。
   よって subT M q = col q :: β を (n + 1) 個。
3. qnS M ρ r L q = add (ρ.v r) (omega E_q)、E_q = one の (n + 1) 個の和（葉の bump の子の bumpTerm は omega (sumN [])。作業 13 の natT の計算と同じ）。
4. τ.v c0 = add (ρ.v r) (omega E_c)（作業 12 の手順 6 と同じ）。E_c = sumN (one :: (children T c0).map (bumpTerm T τ c0))。
5. E_q < E_c を示す。c0 の bump の子は SibDec で先に並ぶ（作業 13 の議論）。c0 の bump の子を j_1, …, j_k とする。
   - (a) ある j_i が子を持つ: その bumpTerm は omega G（G ≠ z、τ.o は ψ の形）で、有限個の one の和より大きい。E_q < E_c。
   - (b) j_1, …, j_k がすべて葉: S1（c0 と q は隣り合う子）から k ≥ n + 1。
     k ≤ n なら、subT M c0 = col c0 :: β を k 個 ++（列が β より小さい子の部分木、または終わり）となり、
     k + 2 列目で subT M q（β）より小さいか尽きるので seqLtB (subT M c0) (subT M q) = true、S1 に反する。
     よって E_c = one の (k + 1) 個の和 ≥ one の (n + 2) 個の和 > E_q。
   - c0 の子は c0 < q < x なので M でも T でも同じです（children_take など）。
6. omega と add の狭義単調性で qnS < τ.v c0（作業 12 と同じ）。
7. 場合分けの入口: DecPUntopR の仮定 `(∃ d ∈ children M q, d < x) ∨ (∃ w ∈ children M r, c0 < w ∧ w < q)` を受け取ります。
   - 右（間に兄弟がある）なら `h` の右。
   - 左で、x より前の q の子に子を持つものがあれば `h` の左。
   - 残りが場合 B（n ≥ 1 は左の仮定から）。場合 A（n = 0）はここには来ません。

## 最上位
- `SeedPFResV3R15`（V3DecPUntopA.lean）の C1ut 欄を `DecPUntopR2` にした `SeedPFResV3R16` と `seedPFResV3R15_of`。
- `SeedVFResV3R18`（pf 欄が `SeedPFResV3R16`）と `seedVFResV3R17_of`。
- `translation_order_res24`、`translation_surj_res24`。形は V3CanonLeafB.lean の res23 と同じ（hCanH3 を使う）。
- 最後に `#print axioms` を decPUntopR_of_R2、translation_order_res24、translation_surj_res24 について。

## 確認
- 単体 check と全体ビルドを、どちらも exit 0 にしてください。sorry は残さないでください。
- 手順 5 の (a) か (b) が 300 行を超えそうなときは、その場合を残りの定義の仮定に足して報告してください。
- 報告は chm でしてください。git は使わないでください。
