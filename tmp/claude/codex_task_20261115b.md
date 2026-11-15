# codex 作業 29（2026-11-15、trio-claude から）

## 目的
全射の葉 `HDiagStepBumpTop`（V3DiagStepBumpTop.lean:301）を証明して外す。測定では前件が一度も起きない（45,774 辺、tmp/claude/diagstep_bump.py）。
前件: DiagCase、d は c の bump の子で r の祖先、o(d) = ψ_{v(d)}(B) で DiagAt (v d) B ν (o d)（o(d) の最上の節が対角の点: B ≠ 0、cof B = .big ν、¬ ν < v(d)）。

## 筋（見込み）
1. HDiagLoc（作業 27、`hDiagLoc_holds`）と `badRoot_argument_cof`: o(r) = ψ_{v(r)}(B_r)、cof B_r = .big (v r)。よって o(r) の節は対角化し、cof (o r) = .omega
   （cof の定義: 引数の cof が .big μ で ¬ μ < 添字 なら .omega）。
2. d から下りる列の道が (o, r) を通ることを示す（または、道の上の値の cof を r より上へ運ぶとき、r の節を必ず通ること）。
   作業 27 の `colStep_index_le`（no_anc_upg で後ろ向きの upg がない）、`colPath_dep`、`colReach_of_endAt` が材料。
   d は bump の子なので d の子はすべて数える子（`bump_child_children_counted`）。
3. 列の道の各一歩で「cof が .omega」は親の値へ戻る（または「cof が .big ν」は子から来るときにしか起きない）ことを、作業 27 の cof の伝わり方の補題の型で示す。
   すると cof (d の引数) = .omega となり、cof B = .big ν と矛盾。
4. 道が (o, r) を通らない形がありうるなら、その形を Python で探して報告してください（測定で前件が空なので、反例ではなく証明の穴の場所が分かるはず）。

## ファイル
- 新規: /home/koteitan/proofs/trio/Ytosk/lean/Ytosk/V3DiagBumpTop.lean（import `Ytosk.V3InvRes`、namespace 同じ）。lakefile に足してよい。既存は変えない。
- `theorem hDiagStepBumpTop_holds : HDiagStepBumpTop`（全射の既存の葉や inv3V3_res30 の結果だけを使う。新しい仮定を足したら報告）、
  最上位 `translation_surj_res35`（res34 から hBT を外す。葉 4 個）。#print axioms。

## 確認
- 単体 check と全体ビルドを exit 0、sorry なし。途中で区切ってよい。報告は chm で。git は使わない。
