[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-closure-frames

種の段に悪い呼び出しがあるとき: `M[n]` で、悪い呼び出しの閉包の枠での 3 条件（`rest`、`ResT1Bv`）

Status: 🚨 未証明

## Lemma

型 `t = 1` で `P_0(x) ≠ r` の段で、種の段 `ζ_0` での悪い呼び出しになる列があるとする。`n ≥ 2`、`B` を `ζ_{n-2}` での悪い呼び出しの集合、`ρP` を `M[n-1]` の評価で `Good3` と `o_P(r) = ζ_{n-2}` をみたすもの、`σ` を `N = M[n]` の評価で、`B` の閉包の外のすべての呼び出しで貼り合わせ（`glueZ`: `D` の外では `M` の値、`D` の上では `fsD(·, ζ_{n-2})`、`x` 以後は `ρP` の写し）に一致するものとする。このとき:

1. （`hVSN`）`i < x` で `o(i)` が閉包に入り、`CL_N(i) = Lc ++ [c]`、`v_N(c) ≠ v_M(c)` のとき: `v_N(c)` の段 `v_M(i)` での成分はどれも `≤ Ω_{v_N(c)}` または `≤ spArg(v_M(i), 0, Σ o_M(Lc))`;
2. （`hHard`）同じ `i`、`c` で、`o_M(c) = ψ_s(y)`、`o_N(c) = ψ_s(y′)`、`v_M(i) < s`、`c` での引き金が `N` でも `M` でも立ち、`y′` の高い部分が `y` の高い部分より小さいとき: `y′` の段 `v_M(i)` での成分はどれも `≤ H s y′`;
3. （`hAbsW`）`i < x` で `v(i)` が閉包に入り、`i` は悪くなく、`i` の行 1・行 2 が 0 でないとき: `V_i` の項 `q ≥ ω^2` で、`M` では `q < W_i`、`N` では `¬ q < W_i` のものは `q ◁ W_i`（`M` の `W_i`）。

Lean: `QnBadRes7`（`V3AT1QnVlt.lean`）と `QnBadRes`（`V3AT1QnKids.lean`）の欄 `rest`。`QnInputsV3` の欄 `rest` と同じ; `ResT1Bv`（`WfQnA15.lean`）; `rest_clean`

## Tree

子はない。この補題は葉である。

## Points

- 使う場所: `WfQnA15.resT1B_of` → `WfQnA8.ResT1B` → 閉包の上のエンジン `WfQnA3.engine_t1B`。
- 悪い呼び出しのない段 `n` では空虚: 閉包が空になる。種に悪い呼び出しがなければ証明済み（`rest_clean`。`bad_seed` を使う）。悪い呼び出しは `graftQ1`、`graftQ2`、`graftQ3` でしか見つかっていない。
- 実測（86 集合の監査。親の README）: 条件 1 は 304,711 件、条件 2 は 676,252 件、失敗 0。条件 3 は 0 件: 前件（`M` では `q < W_i`、`N` では `¬ q < W_i`）が成り立つことがない。したがって、より弱い主張「`q ≥ ω^2` について、`M` で `q < W_i` なら `N` でも `q < W_i`」は同じデータで失敗 0。
- この実行ではこれ以上調べていない。証明は試していない。
