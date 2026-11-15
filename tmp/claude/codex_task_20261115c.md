# codex 作業 30（2026-11-15、trio-claude から）

## 目的
全射の葉 `HDiagBumpArgNe`（V3DiagBumpArg.lean:15）を証明して外す（res36、葉 4 個）。
主張: DiagCase、r は悪い根（t = 1、r = P_1(x)）、d は r の真の祖先で c の bump の子なら、arg(o(d)) ≠ arg(o(r))。測定 22,139 件で例外 0。

## 測定で分かったこと（tmp/claude/argne.py）
- (a) bump の子 d の最後の数える子 e では、いつも v(e) < v(d) で引き金が立たない（22,139 件すべて）。
  d の子は e2 = 0（bump_child_children_counted）なので v(e) = v(P_1 e) + (last v(upg e) か 1)、d は bump の子を持たないので v(d) = v(P_1 d) + ω(1) の形のはず。
  引き金がないので Bd = arg(o d) = （前の状態）+ o(e) で、最後の加数は o(e) = ψ_{v(e)}(arg e)。
- (b) e = r の場合: o(r) の節は対角化する（badRoot_argument_cof: cof Br = .big (v r)、¬ v r < v r）ので cof (o r) = .omega、
  よって cof Bd = .omega ≠ .big (v r) = cof Br。Bd ≠ Br。
- (c) e が r の真の祖先の場合は未整理。注意: 「Br は r の祖先の引数の部分項」は 22,139 件で偽（引き金の書き換え H の低い部分の sub で消える）。
  cof の比較（cof Bd = cof (ψ_{v e}(arg e))、cof Br = .big (v r)）か、作業 29 の ancestor_path_hits_badRoot・cof_frame_omega の型で、
  経路の上の値の cof が .omega のまま上がる条件（子の対角の節が H で消えない）を使うのが見込み。まず Python で小さい例を見てください。

## ファイル
- 新規: V3DiagBumpArgProof.lean（import `Ytosk.V3DiagBumpArg`、namespace 同じ）。lakefile に足してよい。既存は変えない。
- `theorem hDiagBumpArgNe_holds : HDiagBumpArgNe`、最上位 `translation_surj_res36`（葉 4 個: HEngPath・HCntAtG0・HCntStep0・HCntRoot2）。#print axioms。
- (c) が重ければ、(a)・(b) を証明し、(c) の場合だけを狭い残りに切り出して報告。

## 確認
- 単体 check と全体ビルドを exit 0、sorry なし。報告は chm で。git は使わない。
