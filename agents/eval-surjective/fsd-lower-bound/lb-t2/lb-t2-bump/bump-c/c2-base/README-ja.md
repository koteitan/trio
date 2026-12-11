[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-base

場合 C2: 基 `(o, r)` での関係（`BumpBase SubC2`）

状態: 🚨 未証明

## 補題

類 bump の下位の類 C2（`SubC2 A`）: `x` は `q = P_0(x)` の bump の子、`r = P_2(x)`、`q` は `r` の最後の数える子でなく、`upg(x − 1) = some k`。このとき `N = A[k+2]` について

`fsD(o_A(r), k) < o_N(r)`、かつ `o_A(r) = ψ_{v(r)}(X)`、`X ≠ 0`、`X` は後続でない。

Lean: `ALbB.SubC2` (`V3ALbBC1.lean`); `ALbB.BumpBase` (`V3ALbBC.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 2026-11-20 の C2 の接ぎ木で（`agents/std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/c2-q-frame/c2-chain-path` の C2 の行列 19,381 個。`agents/std-has-inv/probe_others_graft.py` に `../p5_cbase.py`。ログ `agents/std-has-inv/c2leaves_c2grafts.log`）: `n = 2 … 5` での狭義の下界 `fsD(o_A(r), k) < o_N(r)`、`X_n = sh^{n−1}(X_1)`、`X_M` の上下界が 77,524 組すべてで成り立つ: 失敗 0。
- 接いだ族で（2026-11-17、計画のステップ 3。`agents/std-has-inv` の `probe_others_graft.py` と `../p5_cbase.py`、`surj_graft.log`）: 基 `fsD(o_A(r), k) < o_N(r)` は副類 C の 5,814 個の行列で `n = 2, …, 5` のそれぞれで成り立ち、C2 の `X_n = sh^(n−1)(X_1)` は 32 件すべてで成り立つ。失敗 0。
- 測定（`../p5_cbase.py`、`n = 2 … 5`）: C2 は、100 MB より小さい 80 集合の 6,000 個までで 1,019 件、大きい 6 集合（それぞれ 100,000 個の標本）で 1 件。対 `(A, n)` は 4,080 個で、狭義の下界・`o_A(r)` の形・上界はどれも例外 0。
- `r` の値（同じ測定）: 4,080 対すべてで `X_n = sh^{n−1}(X_1)`。`X_n` は `o_{A[n]}(r)` の引数、`X_1` は `o_{A.take x}(r)` の引数、`sh = sh V s′`、`s′ = v_N(q)`。C2 にはこれの Lean の定理がない: `seed_r_value_CV3` は `upg(x − 1) = none` を要る。順序保存の側は、C2 を値なしで `SeedFr`・`C2Kids6`・`T2C2RootRel4` によって扱っている。
- 4,080 対すべてで `fsD(X_M, k) < sh^k(X_1)`（`X_M` は `o_A(r)` の引数）。
- 鎖に沿っては、`A.take x` の値は比べる相手として合わない（`../p6_cchain.py`、400 件）: すべてで `v_take(q) ≠ v_N(q)`。`A.take x` では `x − 1` が上げを失うためである。`A` と `A.take x` で値の違う呼び出しに沿って、関係 `fsD(old, k) ≤ sh^k(new)` は `o` の呼び出し 18,880 件中 1,969 件で破れ、値の変わる列の 1,383 個は高い列でない。`r` の引数では成り立つ（1,600 件中 1,600 件）。
- これ以上は調べていない: 今の形の証明は試していない。
- **新しい C2 の行列（2026-12-11。`agents/std-has-inv/c2leaves_ext1.log`）。** `p5_cbase` を `agents/std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/c2-q-frame/c2-chain-path` の `ext1_c2_prefix.json` と `ext1_c2_gen2.json` の C2 の行列 7,193 個に使った: すべての数え上げが真（`X_n = sh^(n−1)(X_1)` と基の上下の評価、組 `(M, n)` 28,772 個）。
