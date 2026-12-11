[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-arg-chain

C1 の場合: `r` の下の枠の鎖が、段の欄を `P_1(b)` に狭めて存在する（`C1ArgChZ4`。前は `C1ArgChZ2`）

状態: 🚨 未証明

## 補題

C1 の場合（`x` は最後の列、`r = P_2(x)`、`q = P_0(x) ≠ r`、`q` は `r` の最後の数える子でない、`upg M (x − 1) = none`）、`T = M.take x` と任意の付値 `τ`、`M` と `ρ`。記法は [c1-lev-t](../README-ja.md) と同じ: `arg_T(c)`・`arg_M(c)` は `o_T(c)`・`o_M(c)` の引数。`CL_M(c) = pre ++ [b]` の枠で `B_M = spArg(v_M(c), 0, Σ o_M(pre))`。`B_M < arg_M(b)` かつ `Ω_{v(c)} < o_M(b)` のとき `b` の手番は `M` で書き換えると言う。項がすべて `Ω_{v_M(b)+1}` 以上の項を高いと言う。`C1ArgChZ4`: `r` で `ArgChZ4` が成り立つ。`c` での `ArgChZ4` は次のどれか:
- `CL_M(c) = []`;
- `CL_M(c) = pre ++ [b]` で、`b` の手番は `M` で書き換えず、`c = P_1(b)` か、`b` の行 2 が `0` で `P_1(b) = r`（`nn`）;
- `CL_M(c) = pre ++ [b]` で、`b` の手番は `M` で書き換え、`pre` が空でなく `arg_T(b)`・`arg_M(b)` がどちらも高いなら `B_M < arg_T(b)` で、`b` で `ArgChZ4` が成り立つ（`tt`）。

これは [c1-lev-t](../README-ja.md) の `C1ArgChZ` から欄 `v_T(b) ⊴ v_M(b)` を除き（その欄は落とす補題から出る: `c1_drop_strong`）、`nn` の段の欄（`c = P_1(b)` か、`b` の行 2 が `0` で `b` が `k` に昇格するなら `v_M(k) ≤ v_M(c)`。この形が `C1ArgChZ2`）を `M` の形だけの主張に置き換えたもの。値は証明済みの事実で戻る（`argZ2_of_Z4`、`c1ArgChZ2_of_Z4`）。`c₀` は `r` の最後の数える子:
- 鎖に沿って `v` は減らない（書き換える枠では `Ω_{v(c)} < o(b)` なので `v(c) ≤ v(b)`: `v_le_of_trig`）。なので `c₀` より下のすべての枠で `v(c₀) ≤ v(c)`;
- `c₀` かその下の列 `b` で `P_1(b) = r` のものは、`c₀` か `r` のより後の子 `k ≤ q` にしか昇格しない（`c1_upg_target`: `upg_spec` で昇格先の行 0 は `e0 r + 1` なので `r` の子。その行 0 を持つ `b` の祖先は `c₀`。`b + 1` は `r` の最後の子 `q` を越えない）;
- `q` までの `r` の子はすべて `q` の列を持つ（`c1_child_col`: `q` は数えず `r` の bump の子でもないので、ある列が `q` に昇格する。すると `P_1(q) = r` で `col q = (e0 r + 1, e1 r + 1, 1)`。これは `r` の子の列の最大で、兄弟は増えない。`t_child_col`）。なので兄弟の事実 `HSibColV3`（最上位の定理の仮定）から `v(k) ≤ v(c₀)`（`sibColU_of_3`、`sibColW_of_U`、`sibColW_far`）。

最上位の定理は `translation_order_res84`・`translation_surj_res94`。残る欄は 2 つ: `nn` の枠での「`c = P_1(b)`、または（`b` の行 2 が `0` で `P_1(b) = r`）」と、`pre` が空でなく引数がどちらも高い `tt` の枠での `B_M < arg_T(b)`。

Lean: `C1ArgChZ4`、`ArgChZ4`、`argZ2_of_Z4`、`v_le_of_trig`、`c1_upg_target`、`c1_child_col`、`c1ArgChZ2_of_Z4`、`translation_order_res84`、`translation_surj_res94`（`V3C1ArgZ4.lean`）。`C1ArgChZ2`、`ArgChZ2`（`V3C1Strong.lean`）。`HSibColV3`、`sibColU_of_3`（`V3SibColLeaf.lean`）、`sibColW_of_U`（`V3SibCol.lean`）、`sibColW_far`（`V3AC2QCutB.lean`）。`t_child_col`（`V3Tame.lean`）。段の欄の使い道: `lev_of_field`（`V3C1ArgZ.lean`）。

## ツリー

子はない。この補題は葉である。

## ポイント

- 測定（2026-12-11。`../probe_x1z.py`、`../x1z_sets.log`）: この欄の鎖は 11 集合の C1 の行列すべて（8 集合の 19,014 個と、`ext1x_t2`・`expP_t2_C`・`std_b` の 117,222 個）で存在する。鎖はいつも `nn` で終わり、深さは 4 以下。
- 段の欄（2026-12-11。`../probe_x1upg.py`、`../x1upg_sets.log`。`../probe_lastv.py`、`../lastv_sets.log`）: 最後の枠では、`P_1(b) = c` と `b` が昇格しないことは同値。そうでないとき `b` は `r` の子 `k`（`P_1(k) = r`。トップでない 3 集合の 529 枠のうち 507 で `k = q`。`c₀` は `r` の最後の数える子）に昇格し、`v(b) ≤ v(k) ≤ v(c₀) ≤ v(c)`。この欄には鎖が要る: 任意の列の最後の数える子では、トップでない 3 集合の 3,257 個の枠で不等式が破れる（最小は 12 列。[c1-lev-t](../README-ja.md) のポイントを見よ）。
- 欄 `B_M < arg_T(b)` が問われる枠は少ない: `descA_unt` で 1、`descA_l15` で 1、`std_b` で 34。引数がどちらも高い他の `tt` の枠では `pre` が空で、そこではこの欄は証明済み（`B = 0`、`CL_T(b) = CL_M(b) ≠ []`）。`descA_unt` の 19 列の例は [c1-lev-t](../README-ja.md) のポイントにある（`r = 0`、`CL_M(r) = [1, 7]`、枠 `(0, 7)` は引数がどちらも高いまま書き換える）。この欄が成り立つ一般的な理由はまだ分からない。
- 狭めた段の欄（2026-12-11。`../probe_x1upg2.py`、`../x1upg2_sets.log`。`../probe_qc0.py`、`../qc0_sets.log`）: 11 集合の C1 の行列すべての最後の枠で、`P_1(b) = c` か、`b` の行 2 が `0` で `P_1(b) = r`。`P_1(b) ≠ c` のとき、その枠は最初の枠でなく（`c ≠ r`）、`b` は `k = b + 1 = q`（1,803 枠）か `b` の祖先 `k = c₀`（49 枠）に昇格する。`c₀` を持つ C1 の行列 136,236 個すべてで `col q = col c₀` かつ `P_1(c₀) = r`。`q` は `c₀` の次の `r` の子とは限らない（22,623 個）ので、隣どうしの形でなく `sibColW_far` を使う。
- この欄の一般形 2 つは使えない（2026-12-11。`../probe_f1f2.py`、`../f1f2_sets.log`）。F1:「`c` の数える子 `b` で行 2 が 0 でないものは `P_1(b) = c`」は SRO 未満の 5,372,424 例で成り立つが SRO 以上では偽（`(0,0,0)(1,1,1)(2,2,1)(3,1,1)` は標準形で SRO 未満でない）。`Inv3W` のどの欄からも出ない。F2:「`c₀` より下で `k` に昇格する列はどれも `v(k) ≤ v(c₀)`」は偽（205 件。18 列: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(2,1,0)(3,2,1)(4,2,0)(5,2,0)(6,1,0)(7,1,0)(5,1,0)(6,2,0)(5,1,0)(6,1,0)(1,1,1)(2,1,1)`、`r = 0`、`q = 16`、`c₀ = 4`、`b = 8`、`k = 7`）。なので値には `P_1(b) = r` が要り、`ArgChZ4` はそれを問う。
