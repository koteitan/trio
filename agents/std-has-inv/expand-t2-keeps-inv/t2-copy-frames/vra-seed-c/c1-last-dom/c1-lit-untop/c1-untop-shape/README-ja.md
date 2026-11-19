[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-untop-shape

`c₀` がトップでない C1 の場合: `q − 1` は `M.take x` での `c₀` の最後の子で、数える子で、`q` へ上がる（`C1UntopShape`）

状態: 🚨 未証明

## 補題

C1 の場合（`q = P_0(x) ≠ r`、`q` は `r` の最後の数える子でない、`upg M (x − 1) = none`）、`T = M.take x`。`CL_T(r) = Lc ++ [c₀]` で `c₀` が `T` でトップでないなら、`q − 1 ∈ CL_T(c₀)`、`T` での `c₀` の子はすべて `≤ q − 1`、かつ `upg M (q − 1) = some q`。

Lean: `C1UntopShape`。`c1LitU_of`・`c1Lit_of2` と最上位の定理 `translation_order_res41`・`translation_surj_res51`（`V3TopC1U.lean`）が使う。

## ツリー

子はない。この補題は葉である。

## ポイント

- 書いたとおりの形で測った（`../../probe_untop_shape.py`、`../../untop_shape_*.log`）: `tmp/claude/expP_t2_C.pkl`（42 個）と接いだ族（219 個）の C1 の行列のトップでない `c₀` 261 個のすべてで成り立つ。`ext1x_t2` にはない。`tmp/claude/expP_t2.pkl` の全体でも同じ 42 個（`../../untop_shape_expP_t2.log`）。トップの場合も `q` へ上がる列は `q − 1` で（`../../probe_c1src.py`）、そこでは `upg M (q − 1) = some q` は証明済み（`V3DecPSplit.lean`。トップの `c₀` と `no_anc_upg` から）。
- 証明は試していない。
