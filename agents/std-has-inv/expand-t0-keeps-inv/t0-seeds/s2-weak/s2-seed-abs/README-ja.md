[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# s2-seed-abs

`g`（`r` がその bump の子）で落とす側の吸収が破れる所でも `AbsAt M M[n] g`（`T0SeedAbsGW`）

状態: 🚨 未証明

## 補題

型 `t = 0` の歩で、`r` が `g = P_0(r)` の bump の子（`g` の行 1・2 が 0 でない）、`τ` が `T = M.take x` の付値、`n ≥ 2`、`σ` が `N = M[n]` の付値とする。`g` で落とす側の吸収が破れる（`v(P_1 g)` の加数 `q` で `W_T(g) ≤ q < W_M(g)` なのに `q ◁ W_M(g)` でないものがある）なら、`AbsAt M N g`: `v(P_1 g)` の加数 `q` で `ω² ≤ q`、`W_N(g) ≤ q < W_M(g)` のものは `q ◁ W_M(g)` を満たす。

Lean: `T0SeedAbsGW`, `t0SeedAbsG_of_W`, `t0_mono_seedG` (`V3AT0SeedMono.lean`), `AbsDropAt`, `absAt_of_drop_mono` (`V3AT0Abs.lean`), `t0SeedS2_of_comp` (`V3AT0SeedComp.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 生成した集合でも前件の例はない（2026-11-20。`agents/std-has-inv/t01_std_b.log`、`t01_std_low10.log`、`resid`）: `std_b` の S2 の配置 31,273 個で落とす側の窓が空でないのは 60 個、`(0,0,0)(1,1,1)` より上で長さ 10 までの標準形の 3,750 個では 2 個で、どれも `q ◁ W_M(g)`。結論の窓は `std_b` で 7 個空でなく、どれも `q ◁ W_M(g)`。
- `g` で落とす側の吸収が成り立つ所では `AbsAt M N g` は証明済み: `W_T(g) ≤ W_N(g)`（`t0_mono_seedG`）なので、`AbsAt` の窓は落とす側の窓の中にある（`absAt_of_drop_mono`）。残るのは破れる場合だけ。
- 測定には前件の事例がない（`../../resid.py`、厳密な `◁`）: 100 MB 未満の 79 集合の全行列（S2 の配置 139,963 件）で、`g` での落とす側の窓が空でないのは 202 配置で、いつも `q ◁ W_M(g)`。7 つの大きい集合（S2 の配置 125,242 件、`../../resid_big.log`）では 280 配置で、いつも `q ◁ W_M(g)`。だからこの主張を試す事例は 1 つもない。
- 前件なしの結論そのもの: `AbsAt M N g` の窓（`n = 2, 3`）が空でないのは 79 集合で 90 件、7 つの大きい集合で 138 件で、いつも `q ◁ W_M(g)`。
- 破れる場合に落とす補題の入力が与えるもの（`weak_of_absDrop_failT`、`V3AT0SeedR2.lean`）: `WkVA (v_τ(g)) (v_M(g))`・`WCSP2 M ρ g (v_τ(g))`、`g` は `M` で数える子を持たない。
- これは [abs-weak](../../../t0-absorb/abs-weak/README-ja.md) の主張を列 `g` で、結論を `AbsAt` だけにしたもの: S2 は `v_N(g) ◁ v_M(g)` を求めていて、`abs-weak` の 2 つの形からはそれが出ない。
- 調べていないこと: S2 の配置で前件がそもそも成り立ちうるか。
