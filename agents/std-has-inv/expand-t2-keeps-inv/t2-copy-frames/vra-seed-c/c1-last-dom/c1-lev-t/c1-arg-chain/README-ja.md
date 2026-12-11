[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-arg-chain

C1 の場合: `r` の下の枠の鎖が、`v(b)` についての欄なしで存在する（`C1ArgChZ2`）

状態: 🚨 未証明

## 補題

C1 の場合（`x` は最後の列、`r = P_2(x)`、`q = P_0(x) ≠ r`、`q` は `r` の最後の数える子でない、`upg M (x − 1) = none`）、`T = M.take x` と任意の付値 `τ`、`M` と `ρ`。記法は [c1-lev-t](../README-ja.md) と同じ: `arg_T(c)`・`arg_M(c)` は `o_T(c)`・`o_M(c)` の引数。`CL_M(c) = pre ++ [b]` の枠で `B_M = spArg(v_M(c), 0, Σ o_M(pre))`。`B_M < arg_M(b)` かつ `Ω_{v(c)} < o_M(b)` のとき `b` の手番は `M` で書き換えると言う。項がすべて `Ω_{v_M(b)+1}` 以上の項を高いと言う。`C1ArgChZ2`: `r` で `ArgChZ2` が成り立つ。`c` での `ArgChZ2` は次のどれか:
- `CL_M(c) = []`;
- `CL_M(c) = pre ++ [b]` で、`b` の手番は `M` で書き換えず、`c = P_1(b)` か、`b` の行 2 が `0` で `b` が `k` に昇格するなら `v_M(k) ≤ v_M(c)`（`nn`）;
- `CL_M(c) = pre ++ [b]` で、`b` の手番は `M` で書き換え、`pre` が空でなく `arg_T(b)`・`arg_M(b)` がどちらも高いなら `B_M < arg_T(b)` で、`b` で `ArgChZ2` が成り立つ（`tt`）。

これは [c1-lev-t](../README-ja.md) の `C1ArgChZ` から欄 `v_T(b) ⊴ v_M(b)` を除いたもの。その欄は落とす補題から出る（`c1_drop_strong`）。残る欄は 2 つ: `nn` の段の欄（`M` だけについての主張）と、`pre` が空でなく引数がどちらも高い `tt` の枠での `B_M < arg_T(b)`。

Lean: `C1ArgChZ2`、`ArgChZ2`（`V3C1Strong.lean`）。段の欄の使い道: `lev_of_field`（`V3C1ArgZ.lean`）。

## ツリー

子はない。この補題は葉である。

## ポイント

- 測定（2026-12-11。`../probe_x1z.py`、`../x1z_sets.log`）: この欄の鎖は 11 集合の C1 の行列すべて（8 集合の 19,014 個と、`ext1x_t2`・`expP_t2_C`・`std_b` の 117,222 個）で存在する。鎖はいつも `nn` で終わり、深さは 4 以下。
- 段の欄（2026-12-11。`../probe_x1upg.py`、`../x1upg_sets.log`。`../probe_lastv.py`、`../lastv_sets.log`）: 最後の枠では、`P_1(b) = c` と `b` が昇格しないことは同値。そうでないとき `b` は `r` の子 `k`（`P_1(k) = r`。トップでない 3 集合の 529 枠のうち 507 で `k = q`。`c₀` は `r` の最後の数える子）に昇格し、`v(b) ≤ v(k) ≤ v(c₀) ≤ v(c)`。この欄には鎖が要る: 任意の列の最後の数える子では、トップでない 3 集合の 3,257 個の枠で不等式が破れる（最小は 12 列。[c1-lev-t](../README-ja.md) のポイントを見よ）。
- 欄 `B_M < arg_T(b)` が問われる枠は少ない: `descA_unt` で 1、`descA_l15` で 1、`std_b` で 34。引数がどちらも高い他の `tt` の枠では `pre` が空で、そこではこの欄は証明済み（`B = 0`、`CL_T(b) = CL_M(b) ≠ []`）。`descA_unt` の 19 列の例は [c1-lev-t](../README-ja.md) のポイントにある（`r = 0`、`CL_M(r) = [1, 7]`、枠 `(0, 7)` は引数がどちらも高いまま書き換える）。この欄が成り立つ一般的な理由はまだ分からない。
