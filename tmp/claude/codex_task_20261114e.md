# codex 作業 26（2026-11-14、trio-claude から）

## 目的
全射の葉 `WfCofC2.HDiagStep` を、作業 24・25 の列の道（ColStep・colPath_value）の仕組みで証明する。
HDiagStep（WfCofC2.lean:96）: 対角の場合、根への経路の 1 辺 c = P_0(d)（d は悪い根 r の祖先）で、
DiagAt a' B ν (ρA.o d) なら、ある a'' で DiagAt a'' B ν (ρA.o c)（B・ν は同じ、添字は変わってよい）。実測 0 失敗（tmp/wf/WfCofC/notes.md）。

## 考え方
DiagAt（FSS.lean:211）の点は、rpSucc と同じ右端の道（rest → 0 でなく後続でない引数 → 引数 0 なら 0 でなく後続でない添字）の上の節 ψ_a(b)
（b ≠ 0、cof b = .big μ、¬ μ < a）。だから「c の道は d の道の後半と合流する」ことと「道の一歩ごとに対角の点が親の値に戻せる」ことを示せばよい。
- d が c の最後の数える子: (o, c) → (o, d) の一歩。c の引数の最後の加数は o(d)（引き金なし）か H s y_d（引き金あり）。
  H の低い部分が 0 でなければ最後の加数は ψ_s(y_d) = o(d) そのもの。低い部分が 0 なら H = y_d で、o(d) の節 ψ_s(y_d) は消えるが、
  o(c) = ψ_{v(c)}(y_d) の節が同じ b = y_d を持つので、点が o(d) の最上の節なら添字を v(c) に替えた点になる（¬ ν < v(c) を確かめる）。
- d が数えない topped な子: d の子はすべて bump の子で CL d = []、o(d) = ψ_{v(d)}(0) なので点は v(d) の中（sub）。
  c の道は直前の数える兄弟の部分木を通り、topped_upgrade_pred の upgrade の一歩で (v, d) に入る（作業 25 の colReach_of_endAt の一部）。
- d が c の bump の子: c の引数は 0 で (o, c) → (v, c) → bump の一歩で d の最後の子 k の (o, k) へ。o(d) の道が o(k) を通るなら合流する。
  o(d) の最上の節に点がある場合は、v(c) の bump の項 ω(Σ o(d の子)) の節 ψ_0(…) に同じ b があるかを確かめる。
- いずれも、まず小さい行列で Python（tmp/claude/rightpath_step.py などを参考）で各場合の点の位置を確かめてから Lean にしてよい。

## ファイル
- 新規: /home/koteitan/proofs/trio/Ytosk/lean/Ytosk/V3DiagStep.lean（import `Ytosk.V3RPReachProof`、namespace 同じ）。lakefile に足してよい。既存は変えない。

## 書いてほしいもの
- `theorem hDiagStep_holds (…必要な仮定…) : WfCofC2.HDiagStep`。仮定は HGood3 など既存の全射の葉に限る（新しい仮定を足したら報告）。
- 最上位: `translation_surj_res31`（V3RPReachProof.lean）から `hDS` を外した `translation_surj_res32`（全射の葉 7 個）。
- 最後に #print axioms を hDiagStep_holds と translation_surj_res32 について。

## 確認
- 単体 check と全体ビルドを exit 0、sorry なし。
- 大きい作業なので途中で区切ってよい（場合ごとに）。通った場合と残った場合（形と最後のゴール）を報告。偽の形が見つかったら、その行列を報告。
- 報告は chm で。git は使わない。
