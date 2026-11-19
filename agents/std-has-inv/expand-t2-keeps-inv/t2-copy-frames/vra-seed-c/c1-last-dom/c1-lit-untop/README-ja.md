[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-lit-untop

`c₀` がトップでない C1 の場合: `M.take x` での `r` の段の `qnS` の成分は、`V` か `X₁` の成分（`C1LitU`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

C1 の場合、`T = M.take x`、`CL_T(r) = Lc ++ [c₀]` で `c₀` は `T` でトップでない、`V = v_M(r)`、`X₁ = t2X1 M r L τ`。`T` での `r` の段 `u ≤ V` と、`qnS` の段 `u` の成分 `g` のすべてについて: `g` は `V` の段 `u` の成分か、`X₁` の段 `u` の成分。

Lean: `C1LitU`、`c1LitU_of_keep`（`V3C1Keep.lean`）。補題 `comps_step_of_arg`・`c1_arg_last_step`・`c1_upg_pred`・`c1_path_v_bound`（`V3C1Chain.lean`）、`bump_link_comps`（`V3C1BumpLink.lean`）、`bump_link_v`（`V3C1Keep.lean`）、`c1_last_on_path`（`V3C1LitChain.lean`）。すべての `c₀` についての主張は `C1Lit`（`V3ACpFSeedCLit.lean`）。

## ツリー

- 🚨 [c1-untop-path](c1-untop-path/README-ja.md) — `c₀` がトップでない C1 の場合: `M.take x` で `q − 1` は `c₀` の子孫で、`c₀` から `q − 1` への行 0 の道の段のうち bump の段でないものはすべて数える子（`C1UntopPath`）
- ✅ [c1-keep](c1-keep/README-ja.md) — `c₀` がトップでない C1 の場合: `c₀` から `q − 1` への道の数える段 `p → a` で、`a = q − 1` か `a` の最後の子が bump の子のとき、`o_T(a)` は `o_T(p)` の引数の加数（`C1Keep`）

## ポイント

- **帰着した（2026-11-20、codex の作業 23〜26。ここで確かめた。公理 `propext`、`Classical.choice`、`Quot.sound`）**: `c1LitU_of_keep` は `C1UntopPath` と `C1Keep` から `C1LitU` を示す。`qnS = V + W` と書く。`q − 1` から `c₀` まで道を上りながら、`W` の段 `u` の成分 `g` について次を運ぶ: `g` は `o_T(a)` の引数の成分であるか、`a = q − 1` か `a` の最後の子が bump の子のときは `v_T(a)` の成分である。
  - `q − 1` で: すべての C1 の枠で `upg M (q − 1) = q`（`c1_upg_pred`）なので、`v_T(q − 1) = qnS`。
  - 数える段 `p → a`（`c1_arg_last_step`: `o_T(p)` の引数は、最後の数える子のあとの `spArg` の一歩）: `o_T(a)` の引数の成分はその一歩で残る（`comps_step_of_arg`）。`v_T(a)` の成分は、`o_T(a)` が残るので残る（`C1Keep`）。
  - bump の段 `a → b → c`: `o_T(c)` の成分は、`v_T(a)` の中の `b` の bump 項の成分（`bump_link_v`）。
  - 段: 道の上で `v_T(a)` は段 `u ≤ V` より下にならない（`c1_path_v_bound`）。
  - `c₀` で: 最後の子は bump の子でないので、成分は `o_T(c₀)` の引数にあり、`X₁` の最後の一歩で残る（`comps_step_of_arg`）。
  最上位の定理 `translation_order_res44`・`translation_surj_res54`（`V3C1Keep.lean`）は、`C1LitU` の代わりに `C1UntopPath` と `C1Keep` を取る。続いて `C1Keep` を `C1UntopPath2` から証明した（codex の作業 27・28、[c1-keep](c1-keep/README-ja.md)）: 最上位の定理 `translation_order_res46`・`translation_surj_res56`（`V3C1KeepBot2.lean`）。`C1UntopPath2` の第 3 の部分は、`RowJ` と新しい行の規則 `RowK` から証明した（codex の作業 29、[c1-untop-path](c1-untop-path/README-ja.md)）: 最上位の定理 `translation_order_res47`・`translation_surj_res57`（`V3InvK.lean`）。葉は `C1UntopPath` だけ。
- **2026-11-19 の道は偽**: `C1UntopShape`（`q − 1` は `c₀` の最後の子で、数える子で、`q` へ上がる。codex の作業 21、`V3TopC1U.lean`）。標準形 `(0,0,0)(1,1,1)(2,1,1)(2,1,0)(3,1,0)(1,1,1)(2,1,1)`（SRO より下。C1 で `r = 0`、`q = 5`、`c₀ = 1`）では、道は `c₀ = 1 → 3 → 4 = q − 1`。`tmp/top/std_b.pkl` の全体では、トップでない `c₀` 5,794 個のうち 2,481 個（道の長さが 2 以上のもの）で偽。前の集合の 261 個は、どれも長さ 1。第 3 の部分 `upg M (q − 1) = q` は、すべての C1 の枠で成り立つ（`c1_upg_pred`）。2026-11-20、いまの帰着の前に、最上位の定理は `C1LitU` に戻した（`translation_order_res43`・`translation_surj_res53`、`V3TopC1LU.lean`）。
- ほかに 2 つの形が `std_b` で偽で、使っていない: 道の段はすべて数える子（bump の段が 26。例 `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(1,1,1)(2,1,1)`、道 `4 → 6 → 7 → 8 → 9` で `8 = bump 7`）。`X₁` は加数 `o_T(c₀)` を持つ（44 個で偽: `X₁` の最後の一歩で引き金が引かれ、`o_T(c₀)` の引数の低い部分が `0`）。
- 使っていない道: 一般の事実 `HLastKid`（どの標準形でも、`a` の最後の子 `b` が bump の子でなければ、段 `u ≤ v(a)` での `o(b)` の成分は `o(a)` の成分。`probe_lastkid.py`、`lastkid_all_levels_std_b.log`: `std_b` のそのような組 46,448,000 個のすべてで、すべての段 `u ≤ v(a)` で失敗 0（段 `0` と `o(a)`・`o(b)` に現れる添字ですべてを尽くす）。最初の版 `lastkid_std_b.log` は段 `0` と `v(c)` で、同じ数）。`C1UntopEnd` と合わせると、成分を道のすべての列の `o_T(a)` に運ぶ（`c1_path_comps`、`V3C1LitChain.lean`）が、`X₁` の最後の一歩が要る `o_T(c₀)` の引数には運ばない: 「`o_T(l₁)` の成分はすべて `o_T(c₀)` の引数の成分」は、トップでない `c₀` 5,794 個のうち 806 個で偽。
- `probe_untop_chain.py`（2 つの葉と運ぶ主張の欄で失敗 0。ログ `untop_chain_*.log`）で測った: `std_b` の全体（トップでない `c₀` 5,794 個）、接いだ族（219）、`tmp/claude/expP_t2_C.pkl`（42）。`tmp/claude/ext1x_t2.pkl` にはトップでない `c₀` がない。`C1LitU` は `W` の成分 11,769 + 86 + 8 個のすべてで成り立つ。
