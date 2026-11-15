[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# drop-keeps-inv

最後の列を除く補題の入力が、すべての標準形の最後の列で成り立つ（`HDropInputsV3`）

状態: ⬜ 未証明

## 補題

`Inv3V3 M ρ rk` を満たす標準形 `M`（`≠ SRO`、長さ `≥ 2`）について、最後の列 `x` を除く補題の5 つの入力が成り立つ（`DropInputsV3 M ρ rk`）:

- `hard`（`HardArg`）: `M.take x` の枠で、最後の数える子が同じ添字 `s > v(i)` で `⊴` の関係にあり、古い子と新しい子がともに状態を書き換え、高い部分が違うとき、新しい引数の段 `v(i)` の成分は `H s y′` 以下
- `vst`（`VSmallNew`）: `v` が変わる `M.take x` の最後の数える子について同じこと
- `ws`（`BumpWeakSrcB2`）と `ab`（`BumpAbsCB2`）: bump の項での強い吸収、または弱い道
- `ua`: `x − 1` が `k` へ上げ、`v(k) = v(P_1(x − 1)) + W`、`W ≠ 0` のとき、`v(P_1(x − 1))` の加数 `q < W` はすべて `q ◁ W`、または弱い条件 `WCSP2` が成り立つ

Lean: `HDropInputsV3`, `DropInputsV3`, `dropV3_of_inputs`, `hDropV3_of_inputs` (`V3DropV3.lean`), `HardArg` (`V3DropStrong.lean`), `VSmallNew` (`V3DropMain.lean`), `BumpWeakSrcB2` (`WfSdP2.lean`), `BumpAbsCB2` (`WfSdH4.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 最後の列を除く補題そのものは証明済み（`drop_all_hardW2B`）。これらの入力から `DropV3 M ρ rk`（`M.take x` の値と `M` の値の関係）が出る。未証明なのは 5 つの入力である。
- 結論 `HDropV3` は多くの場所で使う: `prefix_inv`、文脈 `ctx3`、全射の側の下界（`hEngPath_of`・`hCntAtG0_of`）。
- 以前に見つかった偽の形: 上げでの強い吸収（`UpgAbsX`）、形 `HDropU`（特別な族 `Bad2` を展開した行列で破れる）。今の入力は弱めた条件（`WCS2`・`BumpAbsCB2`）を使う。
- 以前の形のための測定: `tools/probe_dropres.py`。
- 順序保存の核心（`expand-t2-keeps-inv/t2-seed-frames/qr-no-switch` を見る）も、最後の葉の変化が最後の列を除いたときにどう伝わるかについての主張である。
