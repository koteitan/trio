# codex 作業 28（2026-11-15、trio-claude から）

## 目的
全射の葉 `WfCofH2.HGood3`（すべての標準形 A ≠ SRO、A ≠ [] の評価は Good3）と `WfCofH3.HRootSP`（根の値は単一で減る）を、
res30 の順序保存の残りから導いて最上位から外す。全射の葉を 7 個から 5 個にする（HEngPath・HDiagStepBumpTop・HCntAtG0・HCntStep0・HCntRoot2）。

## 材料
- `inv3V3_all`（V3MainV3.lean:52）: HDropV3・HFrameV3・ExpOutV3 0/1/2 から `∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk`。
  Inv3V3（WfExQ1.lean）は cons・good・rank・rootS・rootP の欄を持つ。
- 基の段では `desc3_of_step_enginesV3UU`（V3TranslationAllUV3.lean:22）が、残りから ExpOutV3 0/1/2 を作って `desc3_V3` に渡している。
  同じ材料で `inv3V3_all` を呼べば、基の段の残りから Inv3V3 が出る。
- res30 の残りから基の段の残りへの変換は、`translation_order_res30` → res29 → … → `translation_order_res`（V3TranslationRes.lean）→ `desc3_res` の
  各段の証明の中に書いてある（例: `hCanonHard3_of_sibCol`、`seedVFResV3R20_of`、`c2Kids5_of6`、`t2VRAK_KAG2_of_P` など）。
- 割り当ての一意性: `cons_unique`（WfQnL2.lean:69）・`agree_of_cons`、`good3_congr`（V3Congr.lean）。

## 書いてほしいもの
- 新規: /home/koteitan/proofs/trio/Ytosk/lean/Ytosk/V3InvRes.lean（import は `Ytosk.V3DiagLoc`、namespace 同じ）。lakefile に足してよい。既存は変えない。
1. res30 の section の変数（V3KAG2Prefix.lean と同じ並び）のもとで:
   `theorem inv3V3_res30 : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk`。
   作り方: 各段の変換を合成して基の段の残りを作り、基の段の ExpOutV3 の作り方（desc3_of_step_enginesV3UU）をそのまま使う。
   段ごとに補助の定理を挟んでもよい（段の数だけ小さな定理を並べる形でもよい）。
2. `theorem hGood3_res30 : WfCofH2.HGood3`（inv3V3_res30 と一意性から）。
3. `theorem hRootSP_res30 : WfCofH3.HRootSP`。HRootSP は M = SRO と M = [] も含むので、その 2 つは別に示す（SRO の根は 1 つ、[] の根はない）。
   SRO の場合が重ければ、全射の側で HRootSP を使う所が M ≠ SRO だけかを確かめ、それで足りるなら弱めた形を使ってよい（報告）。
4. 最上位: `translation_surj_res33`（V3DiagLoc.lean）から hG・hRS を外した `translation_surj_res34`（葉 5 個）。#print axioms。

## 確認
- 単体 check と全体ビルドを exit 0、sorry なし。途中で区切ってよい（例: inv3V3_res30 だけ通った段階で報告）。
- 報告は chm で。git は使わない。
