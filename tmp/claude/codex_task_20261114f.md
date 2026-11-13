# codex 作業 27（2026-11-14、trio-claude から）

## 目的
全射の葉 `WfCofC2.HDiagLoc`（対角の場合、悪い根 r で o_A(r) = ψ_ν(B)、B ≠ 0、cof B = .big ν）を、列の道の仕組みで証明する。

## 測定（tmp/claude/diagloc.py、t = 1 の行列 85,387 件、r = P_1(x)）
- (a) (o, r) からの列の道の o の呼び出し (o, i)（最初を除く）では、いつも v(i) > v(r)。
- (b) cof (o(r) の引数) = .big (v(r))、(c) 引数 ≠ 0、道は x に届く。
DiagCase なら lastTy A = 1（hDiagT1_of_RP と rpType_holds）。BRoot A r は t = 1 で r = P_1(x) のはず（定義を確かめてください）。

## 証明の筋（見込み）
- ν = v(r)。終わり: o(x) = ψ_{v(r)+1}(0)（rp_last_type1 と同じ計算: upg x = none、v(x) = v(P_1 x) + 1）で cof は .big (v(r))。
- (o, r) → … → (v, x) の列の道（colReach_of_endAt。r の部分木の最後の列は x）を逆にたどり、各一歩で「値の cof は .big (v r)」を親へ戻す。
  - o の一歩（数える子 e）: 引数の最後の加数は o(e) か H の部分。cof(ψ_{v(e)}(…)) は、中の cof が .big μ で μ < v(e) なら .big μ のまま（(a) で v(r) < v(e)）。
  - v の一歩（upg）: v(i) の最後の加数は last v(k)。bump の一歩: omega の形（Term.lean:61）に注意。大きい引数の omega で cof が保たれるか、
    小さい引数で ψ_0 になって ω に落ちないか（(b) が全件で成り立つので、道の上で起きない理由がある）を確かめる。
  - (a) は値の主張。v(i) = v(P_1 i) + … で、道の上の列の P_1 の鎖が r 以上にとどまることから出る見込み。難しければ (a) を狭い残りとして切り出して報告。
- 作業 24 の V3RPStep.lean（rpSucc 版）と作業 26 の DiagAt 版の補題が型紙になる。

## ファイル
- 新規: /home/koteitan/proofs/trio/Ytosk/lean/Ytosk/V3DiagLoc.lean（import `Ytosk.V3DiagStepBumpTop`、namespace 同じ）。lakefile に足してよい。既存は変えない。
- `theorem hDiagLoc_holds (…既存の全射の葉だけ…) : WfCofC2.HDiagLoc`、最上位 `translation_surj_res33`（res32 から hDL を外す）。#print axioms。

## 確認
- 単体 check と全体ビルドを exit 0、sorry なし。途中で区切ってよい。閉じない場合は形と最後のゴール、新しい残りを足したらその文を報告。
- 報告は chm で。git は使わない。
