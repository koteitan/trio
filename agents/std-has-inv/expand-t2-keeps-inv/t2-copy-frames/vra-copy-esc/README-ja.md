[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# vra-copy-esc

写しの枠で 3 つの上界を外れる成分は、元の列の段にある（`T2VRACopyEsc2`）

状態: 🚨 未証明

## 補題

`N = M[n]`、`P = M[n − 1]`（`n ≥ 2`、どちらも `Good3`）、`i ≥ r` を `P` の列とし、`N` での写しの列 `i + L` の枠（`CL N (i + L) = Lc ++ c :: R`、`o_N(c) = ψ_s(y)`、`pre = spArg(v_N(i + L), 0, Σ_{d ∈ Lc} o_N(d))`）で、引き金が立ち、`y` の高い部分（`Ω_{s+1}` 以上）が 0 でないとする。`u` を `N` での `i + L` の段で `¬ v_N(i + L) < u` となるもの、`g` を `s` の段 `u` の成分で、`Ω_s < g`、`pre < g`、かつ `v_N(i + L)` の段 `u` のどの成分以下でもないものとする。

このとき、`u` は `P` での `i` の段で、`u ≤ v_P(r)`。

Lean: `T2VRACopyEsc2` (`V3T2SmallV3U2.lean`), `t2VRACopyEsc2_of`

## ツリー

子はない。この補題は葉である。

## ポイント

- `T2VRACopyEsc` を弱めたもの（`t2VRACopyEsc2_of`）。`v_N(i + L)` の成分以下でない成分だけを求める。
- 86 集合で失敗 0 と測定されている。未証明。
