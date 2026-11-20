[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-chain-sides

C2 の場合: `c₀` から `q − 1` への鎖の各段と、`c₀` に対する `r` の一歩で、一歩のふるまいは `M` と `M[n]` で同じ（`C2ChainSides`）

状態: 🚨 未証明

## 補題

C2 の場合、`n ≥ 2`、`N = M[n]` とその付値 `σ`（`Cons`、`Good3`）、`CL_M(r) = pre ++ [c₀]`、`s′ = qnS`、`a₀ = v_M(q)`。鎖の段（`ChainSide`）と `r`（`RootSide`）で:
- 数える段 `a → b`（`CountSide`）: `v_M(a) = v_N(a)`、`s′ ≤ v_M(a)`、前の数える子は `o` が変わらない、そして `StepSide`: `a` での `b` についての一歩の引き金の判断は `M` と `N` で同じ。引き金が引かれるとき、引数の低い部分は両方 `0` で引数どうしは `CutA s′ a₀`、または両方 0 でなく高い部分が等しい。
- bump の子 `j` を通る bump の段 `a → c`（`BumpSide`）: `v(P_1(a))` は `M` と `N` で同じ。`j` の子の `o` の和と、`a` の子についての和 `1 + Σ bump 項` は、最後の加数だけが変わり、頭の段が `s′` 以上の共通の接頭辞を残す（`SumTail`、`Retained`）。両方の和の `omega` は、頭の引数の低い側の分岐を切り替えない（`OmegaSide`）。`v(P_1(a)) + omega(…)` は共通の接頭辞を残す（`Retained`）。
- `r` で（`RootSide`）: 前の数える子は `o` が変わらない、`CL_M(r)` の `o_N` は増えない、`RootStepSide`（`StepSide` と同じで、低い部分が `0` のとき `CutA` の代わりに `CutAN`）。

Lean: `C2ChainSides`、`ChainSide`、`RootSide`、`CountSide`、`BumpSide`、`StepSide`、`RootStepSide`、`SumTail`、`Retained`、`OmegaSide`（`V3C2ChainAsm.lean`、名前空間 `Ytosk.AC2`）。最上位の定理 `translation_order_res48`・`translation_surj_res58` の仮定 `hC2Side`。

## ツリー

子はない。この補題は葉である。

## ポイント

- 測った（2026-11-20。`../probe_chainres.py`、ログ `../probe_chainres.log`（`n = 2`）、`../probe_chainres_n3.log`（`n = 2, 3`）。手元の C2 の 9 集合、C2 の行列 8,133 個、16,266 組）: すべての欄で失敗 0。数える段 12,322（引き金なし 8,210、引き金ありで低い部分 0 と切り取り 1,646、引き金ありで低い部分 0 でなく高い部分が等しい 2,466）。bump の段 8,384。`r` の一歩 16,266（引き金なし 13,100、`CutAN` 1,636、高い部分が等しい 1,530）。bump の段ではどれも、和 `G` の頭は添字だけで変わる（`../probe_chainside.py`）ので、`omega_cut_switch_example` の切り替わりは起きない。
- なぜ要るか: `V3C2Chain.lean` の切り取りの補題は、一歩が `M` と `N` で同じ分岐を取るときだけ `CutA` を運ぶ。`omega` を通す一般の運びは偽（`omega_cut_switch_example`）。
- 証明済みの補題から出るはずの部分（まだしていない）: `RootSide.earlier`（`r` の前の数える子は `N` で `o` が変わらない。定理である `C2Kids6` の第 1 の欄）と `RootSide.ordered`（それに加えて、`o_N(c₀)` は `o_M(c₀)` と同じ添字で引数が増えない、`t2C2Kids7_holds`、`V3AQSC2Chain.lean`）。これらを外すと、一歩の欄と bump の欄が残る。
- 証明は試していない。中身の中心は引き金の一致: `N` の引数は `M` の引数の切り取りなので小さく、原理的には引き金が外れうる。
