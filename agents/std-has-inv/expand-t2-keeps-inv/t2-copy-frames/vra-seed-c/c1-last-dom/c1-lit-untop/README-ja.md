[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-lit-untop

`c₀` がトップでない C1 の場合: `M.take x` での `r` の段の `qnS` の成分は、`V` か `X₁` の成分（`C1LitU`）

状態: 🚨 未証明

## 補題

C1 の場合、`T = M.take x`、`CL_T(r) = Lc ++ [c₀]` で `c₀` は `T` でトップでない、`V = v_M(r)`、`X₁ = t2X1 M r L τ`。`T` での `r` の段 `u ≤ V` と、`qnS` の段 `u` の成分 `g` のすべてについて: `g` は `V` の段 `u` の成分か、`X₁` の段 `u` の成分。

Lean: `C1LitU`、`c1Lit_of`（`V3C1Lit.lean`）。すべての `c₀` についての主張は `C1Lit`（`V3ACpFSeedCLit.lean`）。

## ツリー

子はない。この補題は葉である。

## ポイント

- 測定: `c₀` がトップでない C1 の行列は `tmp/claude/expP_t2_C.pkl` に 42 個、接いだ族に 219 個（`ext1x_t2` にはない）。そのすべてで `C1Lit` が成り立つ（`../probe_c1.py`。`agents/std-has-inv` の `t2leaves_expP_t2_C.log`、`surj_graft.log`）。
- そこでの形（`../probe_c1path.py`、`../probe_x1tail.py`）: `q − 1` は `c₀` の最後の数える子で `q` へ上がるので、`v_T(q − 1) = v_T(q) = qnS` で、`o_T(q − 1)` は `o_T(c₀)` の引数の最後の加数。`c₀` の最後の数える子 `d` は `P_1(d) ≠ c₀`、`v_T(d) ≤ v_T(c₀)` なので、`r` の `c₀` での枠は書き換わり、その切り取りは `o_T(d)` を落として `o_T(c₀)` を `X₁` の最後の加数として残す。この 2 つの形の事実があれば、`c1Lit_top` の C の場合として証明できる。
- 証明は試していない。
