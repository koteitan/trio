[← Back](../README-ja.md) | [English](README.md) | [Japanese](README-ja.md)

# bump-c

`q` が `r` の最後の数える子でないときの、類 bump の基 `(o, r)` での関係（`BumpBase SubC`）

状態: 🚨 未証明

## 補題

類 bump の下位の類 C（`SubC A`）: `x` は `q = P_0(x)` の bump の子、`r = P_2(x)`、`q` は `r` の最後の数える子でない。このとき `N = A[k+2]` について

`fsD(o_A(r), k) < o_N(r)`、かつ `o_A(r) = ψ_{v(r)}(X)`、`X ≠ 0`、`X` は後続でない。

ここから `hCntRoot2BumpC_of` が、`HDropV3`・`HFrameV3`・`T2BelowAtV3U2`・すべての標準形の `Inv3V3` のもとで、下位の類 C の `HCntRoot2`（`HCntRoot2BumpC`）を証明する。

Lean: `ALbB.BumpBase`, `ALbB.hCntRoot2Bump_of_base`, `ALbB.hCntRoot2BumpC_of` (`V3ALbBC.lean`); `ALbB.SubC`, `ALbB.HCntRoot2BumpC` (`V3ALbBMain.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 測定（`p5_cbase.py`、`n = 2 … 5`）: 3 つの部分（狭義の下界、`X ≠ 0`、`X` は後続でない）と上界 `o_N(r) < o_A(r)` は例外 0。100 MB より小さい 80 集合の 6,000 個まで: 6,001 件、対 `(A, n)` は 24,004 個（`p5_cbase_all_cap6000.log`）。100 MB を超える 6 集合のそれぞれ 100,000 個の標本: 4,658 件、18,632 対（`p5_cbase_big_cap100000.log`）。
- 順序保存の側と同じく 2 つの場合がある: C1（`upg(x − 1) = none`）と C2（`upg(x − 1) = some k`）。件数: 80 集合で C1 4,982・C2 1,019、大きい 6 集合で C1 4,657・C2 1。
- 構造（上のすべての例で例外 0）: `q` は `A` で上げの的で、topped。`q` へ上げる列は `q − 1`。`o_A(q − 1) = Ω_{v_A(q)}`。`N` では `q` が topped でなくなり、`r` の数える子になる。
- `r` の値: `X_n` を `o_{A[n]}(r)` の引数、`X_1` を `o_{A.take x}(r)` の引数、`V = v(r)`、`s′ = v_N(q)`、`sh = sh V s′` とすると、測定したすべての対で、C1 でも C2 でも `X_n = sh^{n−1}(X_1)`。Lean では C1 について `seed_r_value_CV3`（`V3SeedPF.lean`）がこれである。`CRel` が要り、順序保存の側はそれを 17 個の残りから出している（`V3AQSQRFree.lean` の `seedVFResV3R5_of_R21`、欄 `pf.C1`、そのあと `cRel_of`）。C2 には値の定理がない。
- C1 に残るもの（`N` を含まない形）: `fsD(X_M, k) < sh^{k+1}(X_1)`。`X_M` は `o_A(r)` の引数。測定では `fsD(X_M, k) < sh^k(X_1)` まで成り立つ（C1・C2 とも、42,636 対）。`X_1 < sh(X_1)` は証明済み（`c1_strict_holds`、`V3C1Strict.lean`）なので、`fsD(X_M, k) ≤ sh^k(X_1)` で足りる。
- 下界のエンジンは古い鎖には使えない。`q − 1` を通って `(v, q)` に依存する呼び出し（`r` の最後の数える子の部分木の中）は、どの `n` でも `N` で `A.take x` の値を持つ。`k ≥ 2` ではそのどれでも下界が破れる。`r` の新しい引数は、新しく数える子になった `q` から来る。
- C1 の古い鎖に沿った関係の候補（`p6_cchain.py`。80 集合の 2,000 個まで、1,915 件、`k = 0 … 3`。old = `A` での値、new = `A.take x` での値、`f` は `o` の呼び出しで `sh`、`v` の呼び出しで `shf`）: `fsD(old, k) ≤ f^k(new)` と `fsD(old, k) < f^{k+1}(new)` は鎖のすべての呼び出しで成り立つ（`o` の呼び出し 31,148、`v` の呼び出し 23,120、`r` の引数 7,660）。鎖の列はすべて守られている（`v_A(i) > V`、13,567）。上界 `f^k(new) ≤ old` は `v` の呼び出しと `r` の引数では成り立ち、`o` の呼び出しの 5,652 件で破れる: そこでは添字そのものが古い添字より上へ移るので、運ぶ関係をはさみうち `RO` にはできない。
- C1 の道（実行していない）: 順序保存の側の流れの帰納法は、任意の述語について述べてある（`V3FlowG2.lean` の `flow_sib2`・`flow_top2`。`SV` は `v` の値、`SA` は引数についての述語。源は `q`。`c1_strict_of_rules` と同じ）。`SV d: fsD(v_A(d), k) ≤ shf^k(v_take(d))`、`SA d: fsD(arg_A(d), k) ≤ sh^k(arg_take(d))` と置くと、結論 `SA r` が足りない不等式になる。源は `fsD_lt_tqN'`（`V3ALbBTerm.lean`）で成り立つ。3 つの規則（`hRU`・`hRC`・`hRB`）には 2 つの値（`A` と `A.take x`）についての枠の補題が要るが、まだない: 既存の規則（`V3FlowRulesG.lean`）は `A.take x` だけについて述べている。
- 偽の形: `X = X_M` での `fsD(X, k + 1) ≤ sh(fsD(X, k))`（`p6_cchain.py`: C1 で 2,385 件、C2 で 400 件の破れ。最小は `(0,0,0)(1,1,1)(2,1,1)(2,1,0)(1,1,1)(2,1,1)` の `k = 0`）。よって `k` についての帰納法は `fsD` だけでは進まない。
- C2 では `A.take x` の値は比べる相手として合わない: `v_take(q) ≠ v_N(q)`（400 件中 400 件）。`A.take x` では `x − 1` が上げを失うためである。`A` と `A.take x` で値の違う呼び出しに沿っては、候補の関係が破れ（`o` の呼び出し 18,880 件中 1,969 件）、鎖の列の 1,383 個が守られていない。`r` の引数では成り立つ（1,600 件中 1,600 件）。
- 測定: `p5_cbase.py`（残りと構造）、`p6_cchain.py`（古い鎖に沿った関係）。ログ: `p5_cbase_4sets.log`・`p5_cbase_all_cap6000.log`・`p5_cbase_big_cap100000.log`・`p6_cchain_all_cap2000.log`。
