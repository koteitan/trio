[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-lit-untop

`c₀` がトップでない C1 の場合: `M.take x` での `r` の段の `qnS` の成分は、`V` か `X₁` の成分（`C1LitU`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

C1 の場合、`T = M.take x`、`CL_T(r) = Lc ++ [c₀]` で `c₀` は `T` でトップでない、`V = v_M(r)`、`X₁ = t2X1 M r L τ`。`T` での `r` の段 `u ≤ V` と、`qnS` の段 `u` の成分 `g` のすべてについて: `g` は `V` の段 `u` の成分か、`X₁` の段 `u` の成分。

Lean: `C1LitU`、`c1Lit_of`（`V3C1Lit.lean`）。すべての `c₀` についての主張は `C1Lit`（`V3ACpFSeedCLit.lean`）。

## ツリー

- 🚨 [c1-untop-shape](c1-untop-shape/README-ja.md) — `c₀` がトップでない C1 の場合: `q − 1` は `M.take x` での `c₀` の最後の子で、数える子で、`q` へ上がる（`C1UntopShape`）

## ポイント

- **帰着した（2026-11-19、codex の作業 21。ここで確かめた。`V3TopC1U.lean`、公理 `propext`、`Classical.choice`、`Quot.sound`）**: `c1LitU_of` は、形の事実 `C1UntopShape`（子）と、トップでない場合の decP（`qnS < v_T(c₀)`。`HSibColV3` から `decPSibM_of_sibCol`・`decPUntop_of_R` を通して。`HSibColV3` は最上位の定理がもとから持つ仮定）から `C1LitU` を示す。`v_T(q − 1) = v_T(q) = qnS`、`o_T(q − 1)` は `o_T(c₀)` の引数の最後の加数、`c₀` の `q − 1` での枠は書き換わらない（decP）、そして `X₁` の最後の一歩で書き換わっても、引数の低い部分が `0` でないので `o_T(c₀)` は残る。最上位の定理 `translation_order_res41`・`translation_surj_res51` は `C1LitU` の代わりに `C1UntopShape` を取る。
- 測定: `c₀` がトップでない C1 の行列は `tmp/claude/expP_t2_C.pkl` に 42 個、接いだ族に 219 個（`ext1x_t2` にはない）。そのすべてで `C1Lit` が成り立つ（`../probe_c1.py`。`agents/std-has-inv` の `t2leaves_expP_t2_C.log`、`surj_graft.log`）。
- そこでの形（`../probe_c1path.py`、`../probe_x1tail.py`）: `q − 1` は `c₀` の最後の数える子で `q` へ上がるので、`v_T(q − 1) = v_T(q) = qnS` で、`o_T(q − 1)` は `o_T(c₀)` の引数の最後の加数。`c₀` の最後の数える子 `d` は `P_1(d) ≠ c₀`、`v_T(d) ≤ v_T(c₀)` なので、`r` の `c₀` での枠は書き換わり、その切り取りは `o_T(d)` を落として `o_T(c₀)` を `X₁` の最後の加数として残す。この 2 つの形の事実があれば、`c1Lit_top` の C の場合として証明できる。
- 証明は試していない。
