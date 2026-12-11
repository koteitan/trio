[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-drop-abs

C1 の場合: 落とした `M.take x` の吸収が、`q` 以外の列で成り立つ（`C1AbsW`）

状態: 🚨 未証明

## 補題

C1 の場合は [c1-lev-t](../README-ja.md) と同じ。`T = M.take x` と任意の付値 `τ`、`M` と `ρ`。列 `i` の bump 項を `bumpW(i) = ω^(1 + Σ_j bumpTerm(i, j))`（`j` は `i` の子を動く）と書き、`T` では `τ` で、`M` では `ρ` で取る。`C1AbsW`: 行 1 と行 2 が 0 でない列 `i < x`、`i ≠ q` と、`v_M(P_1 i)` の加数 `s`（`i` に行 1 の親がなければ `0` の加数）について、`s ≥ ψ_0(2)`、`s ≥ bumpW_T(i)`、`s < bumpW_M(i)` なら `s ◁ bumpW_M(i)`（`AbsAt`）。

これはエンジン `deps_lhd_gen` が落とした `T` について要る仮定 `AbsWN` の、`q` 以外の列の部分。`q` では証明済み（`c1_drop_dep`）。[bump-abs](../../../../../../drop-keeps-inv/bump-abs/README-ja.md) の強い選択肢を C1 の場合に限ったもの。

Lean: `C1AbsW`（`V3C1Strong.lean`）、`AbsAt`（`WfAbsWEta.lean`）、`AbsWN`（`V3T0D.lean`）、`bumpW`（`V3BumpDrop.lean`）。

## ツリー

子はない。この補題は葉である。

## ポイント

- 測定（2026-12-11。`../probe_x1abs.py`、`../x1abs_sets.log`。`../x1z_sets.log` の 11 集合の C1 の行列すべて）: 前件は `q` 以外の列では一度も成り立たない。行 1 と行 2 が 0 でなく `bumpW_T(i) ≠ bumpW_M(i)` の列 `i ≠ q`（247,376 個）では、`v_M(P_1 i)` の加数がすべて `bumpW_T(i)` 未満か（うち 201,259 個は `v_M(P_1 i) = 0`）、ある加数が `bumpW_M(i)` 以上で（3,381 個）間に入る加数はない。そのすべてで `P_1(i) = P_0(i)`。`q` では前件が 93 列で成り立ち、結論も成り立つ（Lean で証明済み: `bumpW_T(q) = ω^S`、`bumpW_M(q) = ω^(S+1)` で、間の加数は `ω^S ◁ ω^(S+1)`）。
- 効く場所: `D = DepS M {v(q)}` の外の列 `i` では bump 項は `T` と `M` で同じ（子が `D` に入る bump の子があれば、規則 `vbump` で `i` も `D` に入る）ので、前件は空。これは議論で、Lean にはまだない。なので数えるのは `D` の列で行 1 と行 2 が 0 でないものだけ。`vsh_S` から、そのような列は最後の bump の子 `j` を持ち、`j` の bump 項は `j` の最後の子を通してだけ変わる。
- 落とす補題の入力から出ない理由: `DropInputsV3` の欄 `ab`（`BumpAbsCB2`）には弱い選択肢（`WkVA`・`WCSP2`・`CntX`）があり、`CntX` は数える子のない列ではいつも成り立つ。`D` の列で `v` が変わるものは数える子を持たない（`uncnt_of_depvS`）。
