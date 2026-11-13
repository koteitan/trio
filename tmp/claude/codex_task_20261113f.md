# codex 作業 15（2026-11-13、trio-claude から）

## 目的
残り `QRNoSwitchC`（V3QRNoSwitchC.lean）を、`upg M (r + L - 1) ≠ none` の場合だけの残り `QRNoSwitchD` に狭めます。
- 実測（6 集合、M で引き金が立ち B' ≠ 0 の 2697 件）: upg_M(x − 1) = none の 2637 件ではいつも o_T(c) = o_M(c)。
  upg_M(x − 1) ≠ none の 60 件ではいつも o_T(c) ≠ o_M(c)。
- o_T(c) = o_M(c) なら y' = y なので、QRNoSwitchC の結論は仮定 `lt B' y = true` そのものです。

## ファイル
- 新規: /home/koteitan/proofs/trio/Ytosk/lean/Ytosk/V3QRNoSwitchD.lean
- import は `Ytosk.V3DecPUntopB`（作業 14 のファイル）。作業 14 がまだ通っていなければ `Ytosk.V3CanonLeafB` にして、最上位は res23 から作ってください（そのときは報告で知らせてください）。
- namespace と open は同じです。lakefile.toml の roots の最後に "Ytosk.V3QRNoSwitchD" を足してよいです。既存のファイルは変えないでください。

## 書いてほしいもの

1. 値が変わらないこと（中心の補題。仮定は必要に応じて増減してかまいません）:
```lean
theorem qr_c_unchanged {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (I : Inv3W M ρ rk) {r L : Nat} {Lc : List Nat}
    (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r) (hq : par M 0 (r + L) = some r)
    (hCL : CL M r = Lc ++ [r + L]) (hun : upg M (r + L - 1) = none)
    {τ : Valn} (hτ : Cons (M.take (r + L)) τ) {L' : List Nat} {c : Nat} (hLc : Lc = L' ++ [c])
    (hcl : CL M c ≠ []) : τ.o c = ρ.o c := by
  sorry
```

2. 残りの定義:
```lean
def QRNoSwitchD (M : Mat) (ρ : Valn) (r L : Nat) (Lc : List Nat) : Prop :=
  upg M (r + L - 1) ≠ none → QRNoSwitchC M ρ r L Lc
```

3. 証明してほしい定理（仮定は `qrNoSwitchB_of_C` と同じ）:
```lean
theorem qrNoSwitchC_of_D {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) {r L : Nat} {Lc : List Nat}
    (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some r) (hXu : ∀ i, upg M i ≠ some (r + L))
    (hCL : CL M r = Lc ++ [r + L]) (hD : QRNoSwitchD M ρ r L Lc) : QRNoSwitchC M ρ r L Lc := by
  sorry
```
   手順: upg M (x − 1) ≠ none なら hD。= none なら、QRNoSwitchC の仮定から y ≠ z（`lt B' y`）、
   よって CL M c ≠ []（作業 10 と同じ: `o_cl_eq` で y は CL M c の和の spArg）。`qr_c_unchanged` で τ.o c = ρ.o c、
   `psi.injEq` で y' = y、結論は仮定 `lt B' y = true`。

## 補題 1 の証明の手がかり（x = r + L、T = M.take x）
- 値の一致は `chg_off`（使い方は V3T2VRASV.lean の `o_take_before_last`）: `¬ ChgX M x true c` を示せば τ.o c = ρ.o c。
- `ChgX`（V3Chg.lean）の源は leaf（x）、supg（upg(x − 1) ≠ none）、scnt、snb（x が i の bump の子）。伝わり方は ochild・ov・vpar・vupg・vbump。
- `chg_struct`（V3ChgS.lean）: ChgX M x false d（d < x）なら TopC M x d（T で topped、T で数える子がない、P_1 の子がない）。
  ICC: x − 1 の祖先でない列の変化は「次の列」から入る（`no_chg_before_c0` が c0 より前の兄弟でこれを使っています）。
- c の部分木の列には変化の源がないことを、x − 1 から c への経路と、経路の外（ICC）に分けて示す見込みです:
  - x − 1: 子がない（x の親は r で、x − 1 ≥ c > r）。v(x − 1) の変化は supg（hun で起きない）、vpar（親が TopC なら P_1 の子を持たないので起きない）、
    vupg（upg M (x − 1) = none）、vbump（子がない）のどれでもない。
  - 経路上の列 d の o の変化は ochild（経路の子から、帰納法）か ov（v の変化 → TopC → T で数える子がない）。
    v の変化の vupg の行き先 k が c なら、c は T で数える子を持つ（作業 11 の `qr_c_facts` の中の議論: CL M c ≠ [] の元は T でも数える）ので TopC でない。
  - scnt の変化は `cnt_change` で「x が子」か「upg の関係」に分かれ、どちらも hun と x の親が r であることから起きないはずです。
- 帰納法の形は `no_chg_before_c0` に倣ってください（c からの距離 n についての帰納法など）。

## 最上位
- 作業 14 の `SeedPFResV3R16` の qr 欄を `QRNoSwitchD` にした `SeedPFResV3R17` と `seedPFResV3R16_of`。
- `SeedVFResV3R19` と `seedVFResV3R18_of`、`translation_order_res25`、`translation_surj_res25`（作業 14 の res24 と同じ形）。
- 最後に `#print axioms` を qr_c_unchanged、qrNoSwitchC_of_D、translation_order_res25、translation_surj_res25 について。

## 確認
- 単体 check と全体ビルドを、どちらも exit 0 にしてください。sorry は残さないでください。
- 補題 1 が通らないときは、ChgX のどの場合が閉じないかを、最後のゴールと一緒に報告してください（補題 1 を仮定に置いて先に進めないでください）。
- 報告は chm でしてください。git は使わないでください。
