[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-kids

C2 の場合: `M[n]` での `r` の数える子の値（`C2Kids6`）

状態: 🚨 未証明

## 補題

C2 の場合、`n ≥ 2`、`Good3` を満たす `N = M[n]` の付値 `σ`、`CL M r = Lc0 ++ [c0]`、形 `C2Len1 M q c0` でないとき:

1. `c0 − 1` が `c0` へ上げるなら、すべての `d ∈ Lc0` で `o_N(d) = o_M(d)`
2. `c0` が `M` で数える子を持ち、`o_N(c0) = ψ_s(y)`、`y ≠ 0` なら、`o_M(c0) = ψ_s(yM)` で `y ≤ yM`

Lean: `C2Kids6`, `T2C2Kids6` (`V3C2Kids6.lean`), `C2Len1` (`V3C2Shape2.lean`), `depS_C2_gen`

## ツリー

子はない。この補題は葉である。

## ポイント

- 第 1 欄は、`c0 − 1` が `c0` へ上げない場合は証明済み（`depS_C2_gen`: 形を使わない、依存の閉包の押さえ）。残りは上げる場合だけである。
- 第 2 欄は、経路の長さ 2（`c0 → w1 → q − 1`）の 4 つの枠についての主張。`c0` での引き金の切り替わりで、`../t2-seed-frames/qr-no-switch` と同じ核心である。
- 86 集合で失敗 0 と測定されている。未証明。
