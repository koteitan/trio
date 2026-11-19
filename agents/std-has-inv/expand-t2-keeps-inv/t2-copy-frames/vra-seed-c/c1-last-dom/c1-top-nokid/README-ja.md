[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-top-nokid

C1 の場合: `M.take x` での `r` の最後の数える子 `c₀` がトップなら、`c₀` は数える子を持たない（`C1TopNoKid`）

状態: ✅ 証明済み

## 補題

C1 の場合（`q = P_0(x) ≠ r`、`q` は `r` の最後の数える子でない、`upg M (x − 1) = none`）、`T = M.take x`。`CL_T(r) = Lc ++ [c₀]` で `c₀` が `T` でトップ（最後の子が bump の子）なら、`CL_T(c₀) = []`。

Lean: `C1TopNoKid`。`c1Lit_top`・`c1Lit_of`（`V3C1Lit.lean`）が使う。証明: `cl_nil_of_topped`・`c1TopNoKid_holds`（`V3C1NoKid.lean`）。

## ツリー

子はない。この補題は葉である。

## ポイント

- **証明済み（2026-11-20、codex の作業 22、ここで確認。`V3C1NoKid.lean`、公理は `propext`・`Classical.choice`・`Quot.sound`）。** C1 の前提は要らない。`R0P`・`Z2`・`SibDec`・`Z1C`・`BumpE2`（`Inv3W` の欄）を持つ行列の接頭辞 `M.take k` で、トップの列 `c` の子はすべて bump の子である（`cl_nil_of_topped`）。最後の子が `bump c = (e0(c) + 1, e1(c), 1)` なので `e2(c) = 1`（`BumpE2`）。どの子 `d` も `e0(d) = e0(c) + 1`（`R0P`）、`e1(d) ≤ e1(c)`（`Z1C`、SRO より下）、`e2(d) ≤ 1`（`Z2`）、`col d ≥ bump c`（`SibDec`）なので、`col d = bump c`。`c1TopNoKid_holds` は `Inv3W` だけを取る。最上位の定理 `translation_order_res42`・`translation_surj_res52`、続いて `res43`・`res53`（`V3TopC1LU.lean`）は `hNK` を持たない。
- 測定（`../probe_c0kids.py`、`../c0kids_ext1x_t2.log`、`../c0kids_expP_t2_C.log`、`../c0kids_graft_family.log`）: `tmp/claude/ext1x_t2.pkl`、`tmp/claude/expP_t2_C.pkl`、接いだ族の C1 の行列のトップの `c₀`（99,409 個）のすべてで、`T` での `c₀` の子はすべて bump の子（なので数える子はない）、`col c₀ = col q`、`x` より前の `q` の子は bump の子か、子がない。証明は、より強い形「トップの `c₀` の子はすべて bump の子」を通すかもしれない。
- `tmp/claude/expP_t2.pkl` の全体（`../untop_shape_expP_t2.log`、`../probe_untop_shape.py`）でも、C1 の行列は `expP_t2_C` と同じ 92,388 個で、トップの `c₀` 92,346 個のすべてで `C1TopNoKid` が成り立つ。
- なぜ要るか: 数える子がなければ `o_T(c₀) = Ω_{v_T(c₀)}` で、`r` の `c₀` での枠は書き換わらないので、`X₁` は加数 `o_T(c₀)` で終わり、その成分を保つ（`../probe_x1tail.py`）。
