[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-root-frames

C2 の場合: すべての `M[n]` で `r` の枠が種の性質を満たす（`SeedFr QPF`・`SeedFr QVF`）

状態: ⬜ 未証明

## 補題

C2 の場合: `P_0(x) = q ≠ r`、`q` は `r` の最後の数える子でない、`upg M (x − 1) = some k`。`n ≥ 2` と、`Good3` を満たす `M[n]` の付値 `σ` について、`M[n]` での種の列 `r` の各枠は、`QPF`（`PH3cG`・`FC3` のための種の性質）と `QVF`（`VSmallF`・`FrameClosed` のための種の性質）を満たす。

Lean: `SeedFr` (`V3PSeedAllG.lean`), `QPF` (`V3SeedPFAll.lean`), `QVF` (`V3SeedVFAll.lean`); fields `SeedPFResV3R19.C2r`, `SeedVFResV3R21.C2r`

## ツリー

子はない。この補題は葉である。

## ポイント

- 86 集合で失敗 0 と測定されている。未証明。
- 今の形では調べていない。関連: 同じ場合の `r` の数える子の値は、`../../c2-kids` と `../../c2-root-rel` が押さえる。
