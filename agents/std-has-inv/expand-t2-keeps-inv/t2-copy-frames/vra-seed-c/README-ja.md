[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# vra-seed-c

C の場合: `M[n]` での `r` の枠が `VSmallRAll` の条件を満たす（`T2VRASeedC`）

状態: ⬜ 未証明

## 補題

C の場合（`P_0(x) = q ≠ r`、`q` は `r` の最後の数える子でない）、`n ≥ 2`、`Good3` を満たす `N = M[n]` の付値 `σ`。`N` での `r` の各枠（`CL N r = Lc ++ c :: R`）と、`N` での `r` の段 `u` について: `QVRAt (v_N(r)) (Lc.map o_N) (o_N(c)) u`。

Lean: `T2VRASeedC`, `T2SVc0`, `t2VRASeedSVC_of` (`V3T2VRASV.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- sv の場合の部分は証明済み（`t2VRASeedSVC_of`、`T2SVc0` から）。
- 86 集合で失敗 0 と測定されている。未証明。
