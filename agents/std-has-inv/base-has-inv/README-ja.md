[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# base-has-inv

`SRO[n]` は不変条件を持つ

状態: ✅ 証明済み

## 補題

`SRO[n] ≠ []` となる `n` について、行列 `SRO[n]` は `Inv3V3` を満たす付値を持つ。

Lean: `hBaseR` (`V3MainV2.lean`), `Inv3V2.toV3` (`WfExQ1.lean`), the case `M = SRO` in `inv3V3_all`

## ツリー

子はない。この補題は葉である。

## ポイント

- 仮定なしで証明済み。ここでやることは残っていない。
- 基底は古い束 `Inv3V2` で述べてあり、`Inv3V2.toV3` で移している。
