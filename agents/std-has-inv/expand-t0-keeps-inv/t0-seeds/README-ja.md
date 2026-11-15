[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t0-seeds

`g = P_0(r)` のまわりの値は `M[n]` で `◁` の意味で下がる（`T0SeedsN`）

状態: ⬜ 未証明

## 補題

型 `t = 0` の歩で、`n ≥ 2`、`N = M[n]` の付値 `σ`、`g = P_0(r)` について:

- S1: `r` が `g` の数える子なら、`o_M(g) = ψ_{v(g)}(X)`、`o_N(g) = ψ_{v(g)}(X′)`、`o_N(g)` は標準形、`o_N(g) ◁ o_M(g)`、さらにすべての段の集合 `U` で `RClaimU U ρ σ g`
- S2: `r` が `g` の bump の子（`g` の行 1・2 が 0 でない）なら、`v_N(g) ◁ v_M(g)`
- S3: `g` が `p = P_0(g)` の bump の子（`p` の行 1・2 が 0 でない）なら、`v_N(p) ◁ v_M(p)`

Lean: `T0SeedsN` (`V3T0Bad.lean`), `RClaimU` (`V3RelRU.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 86 集合で失敗 0 と測定されている。未証明。
- `◁` から `<` が出る。全射の側の `t = 0` の下界は、上界を S1・S2・S3 から取っている（`hCntAtG0_of`・`hT0BaseB_of`・`hT0BaseP_of`）。
- `o_N(g)`・`v_N(g)`・`v_N(p)` の具体的な形は、下界のために Lean で計算してある（`V3LBT0.lean` の `t0_og_lb`、`V3LBT0B.lean` の `t0_base_B`・`t0_base_P`）。この計算が S1〜S3 の証明を短くするかは確かめていない。
- 測定した基の類（`tmp/claude/t0base.py`、4 集合、各 6,000 行列まで、`n = 2, 3`）: `r` が `g` の数える子で写しの根がすべて数える子（15,880）、最初の写しの根が数えない子（264）、`r` が `g` の bump の子（3,726）、`g` が `p` の bump の子（854）。
