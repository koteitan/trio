# codex 作業 16（2026-11-13、trio-claude から）

## 目的
残り `DecPUntopR2`（V3DecPUntopB.lean。T = M.take x の値 τ を含む）を、M だけの主張 `DecPSibM` に置き換えます。
- DecPSibM: M の中で、隣り合う同じ列の兄弟 c0 < q について ρ.v q ≤ ρ.v c0（SibColW（V3SibCol.lean）の 1 つの場合）。
- 理由:
  - qnS < ρ.v q: M では q の最後の子 x は葉の bump の子なので、ρ.v q の指数は qnS の指数に omega z を 1 つ足したもの。
  - τ.v c0 = ρ.v c0: c0 は T で topped でないので、`chg_struct` から ChgX M x false c0 は起きない（TopC は T で topped を含む）。
  - よって qnS < ρ.v q ≤ ρ.v c0 = τ.v c0。

## ファイル
- 新規: /home/koteitan/proofs/trio/Ytosk/lean/Ytosk/V3DecPSibM.lean
- import は作業 15 のファイル `Ytosk.V3QRNoSwitchD`。namespace と open は同じです。
- lakefile.toml の roots の最後に "Ytosk.V3DecPSibM" を足してよいです。既存のファイルは変えないでください。

## 書いてほしいもの

1. 残りの定義:
```lean
def DecPSibM (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ Lc c0, CL (M.take (r + L)) r = Lc ++ [c0] → topped (M.take (r + L)) c0 = false →
    ((∃ d ∈ children M q, d < r + L ∧ children M d ≠ []) ∨ (∃ w ∈ children M r, c0 < w ∧ w < q)) →
    ρ.v q ≤ ρ.v c0
```

2. 証明してほしい定理（前提は `decPUntopR_of_R2` と同じ）:
```lean
theorem decPUntopR2_of_sib {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hun : upg M (r + L - 1) = none) (h : DecPSibM M ρ r L q) : DecPUntopR2 M ρ r L q := by
  sorry
```

## 証明の手順（x = r + L、T = M.take x）
1. qnS M ρ r L q < ρ.v q。
   - ρ.v q = vRhs M ρ q（`I.cons`）。e1 q ≠ 0、e2 q ≠ 0（x は q の bump の子、`c_q_facts` と `I.be`）。
     par M 1 q = some r（`par1_of_child`。decP_of_split の c0 と同じ。e1 r < e1 q）。
   - children M q = (x より前の子) ++ [x]（`children_split_x`）。children M x = []（x は最後の列）なので
     bumpTerm M ρ q x = omega (sumN []) で、これは z でない。
   - よって ρ.v q の指数 = sumN (one :: bts ++ [omega (sumN [])]) は sumN (one :: bts) より真に大きい
     （bts = x より前の子の bumpTerm。qnS の filter と同じ並び）。omega と add の狭義単調性（作業 12・14 と同じ）で結論。
2. τ.v c0 = ρ.v c0。
   - `chg_struct`（V3ChgS.lean）: ChgX M x false c0 かつ c0 < x なら TopC M x c0 で、その中に T で topped がある。
     仮定 topped T c0 = false と矛盾するので ¬ ChgX M x false c0。
   - `chg_off`（使い方は V3T2VRASV.lean の `o_take_before_last`）の v の側で τ.v c0 = ρ.v c0。
3. 1 と `h` と 2 をつなぐ。

## 最上位
- 作業 15 の `SeedPFResV3R17` の C1ut 欄を `DecPSibM` にした `SeedPFResV3R18` と `seedPFResV3R17_of`。
- `SeedVFResV3R20` と `seedVFResV3R19_of`、`translation_order_res26`、`translation_surj_res26`（res25 と同じ形）。
- 最後に `#print axioms` を decPUntopR2_of_sib、translation_order_res26、translation_surj_res26 について。

## 確認
- 単体 check と全体ビルドを、どちらも exit 0 にしてください。sorry は残さないでください。
- 通らない手順があれば、その番号と最後のエラーを報告してください。
- 報告は chm でしてください。git は使わないでください。
