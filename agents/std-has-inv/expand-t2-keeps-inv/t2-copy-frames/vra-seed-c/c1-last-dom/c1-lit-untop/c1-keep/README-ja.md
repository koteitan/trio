[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-keep

`c₀` がトップでない C1 の場合: `c₀` から `q − 1` への道の数える段 `p → a` で、`a = q − 1` か `a` の最後の子が bump の子のとき、`o_T(a)` は `o_T(p)` の引数の加数（`C1Keep`）

状態: ✅ 証明済み

## 補題

C1 の場合、`T = M.take x`、`τ` は `T` の付値、`CL_T(r) = Lc ++ [c₀]` で `c₀` はトップでない。`c₀` からの行 0 の道の上の列 `p` と、`q − 1` への道の上のその子 `a` で `col a ≠ bump p` のものについて: `a = q − 1` か、`T` での `a` の最後の子が bump の子なら、`o_T(a)` は `argT T τ p`（`o_T(p)` の引数）の加数。つまり、`p` での最後の数える子 `a` についての `spArg` の一歩は `o_T(a)` を落とさない: 引き金が引かれないか、`o_T(a)` の引数の低い部分が `0` でない。

Lean: `C1Keep`。`c1LitU_of_keep`（`V3C1Keep.lean`）が使う。証明: `c1Keep_of`（`V3C1KeepBot.lean`。`C1UntopPath`・decP・`C1KeepBot` から）と `c1KeepBot_of`（`V3C1KeepBot2.lean`。`C1UntopPath2` と decP から）。

## ツリー

子はない。この補題は葉である。

## ポイント

- **証明済み（2026-11-20、codex の作業 27・28。ここで確かめた。公理 `propext`、`Classical.choice`、`Quot.sound`）**。形の葉 `C1UntopPath2`（[c1-untop-path](../c1-untop-path/README-ja.md)）と decP（最上位の定理の仮定 `HSibColV3` から）から。
  - bump の場合（`a` の最後の子が bump の子）: `a` はトップなので `CL_T(a) = []`（`cl_nil_of_topped`）、その引数は `0` で、`p` での一歩は引き金が引かれない（`B < 0` が要る）。なので `o_T(a)` は最後の加数。
  - `a = q − 1` の場合: `qnS < v_T(p)` なら `p` での一歩は引き金が引かれない。`p = c₀` ではこれは decP。`p ≠ c₀` では `C1KeepBot` で、道に沿った `v_T(c₀) ≤ v_T(a)` で証明した（`anchor_le`）: `P_1(a) = r` で行 2 が `1` でない道の列は `c₀` へ上がる（列が `(e0(r) + 1, e1(a), 1)` の祖先は `c₀` だけ）ので `v_T(a) = v_T(c₀)`。ほかの道の列は `P_1(a)` が道の上にあり、`v_T(P_1(a)) ≤ v_T(a)`。
  - 最上位の定理 `translation_order_res46`・`translation_surj_res56`（`V3C1KeepBot2.lean`）は `C1UntopPath2` だけを取る。
- `../probe_untop_chain.py`（欄 `keep`）で測った。失敗 0: `tmp/top/std_b.pkl` の全体で、`a = q − 1` の段 5,794 と、`a` の最後の子が bump の子の段 26（`../untop_chain_std_b.log`）。接いだ族で 219、`tmp/claude/expP_t2_C.pkl` で 42 で、どれも `a = q − 1`。
- なぜ要るか: これらの段では、`W` の成分は添字 `v_T(a)` にある（`q − 1` では `v_T(q − 1) = qnS` だから。bump の子の上では、その bump 項が `v_T(a)` の加数だから。`bump_link_v`）。引き金が引かれて低い部分が `0` の一歩は引数だけを残す（`H s y = y`）ので、添字は失われる。ほかの段では成分は引数にあり、`comps_step_of_arg` が条件なしに運ぶ。
- `a = q − 1` では `qnS < v_T(p)` から出る（このとき引き金は引かれない）。これは 5,794 個すべてで成り立つ（欄 `bottom`）。`c₀` が `q − 1` の親のときは、トップでない場合の decP で、最上位の定理の仮定 `HSibColV3` から証明済み（`decPUntop_of_R`、`V3DecPUntopA.lean`。`c1LitU_of` が使った）。
- 同じ「落とさない」は一般には偽: `c₀` 自身で、最後の数える子を `l₁` とすると、5,794 個のうち 806 個で `o_T(l₁)` は `o_T(c₀)` の引数の加数でない（引き金が引かれ、低い部分が `0`）。そこでは `W` の成分は `o_T(l₁)` の引数にあり、それでも運ばれる。
