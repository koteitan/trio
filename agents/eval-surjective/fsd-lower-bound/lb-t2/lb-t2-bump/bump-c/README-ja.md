[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# bump-c

`q` が `r` の最後の数える子でないときの、類 bump の `HCntRoot2`（`HCntRoot2BumpC`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

類 bump の下位の類 C（`SubC A`）: `x` は `q = P_0(x)` の bump の子、`r = P_2(x)`、`q` は `r` の最後の数える子でない。このとき `N = A[k+2]` と最後の根 `Rt` について `fsD(o_A(Rt), k) ≤ o_N(Rt)`。

基 `(o, r)` より上の鎖は証明済みなので、主張は基での関係（`BumpBase SubC`: `fsD(o_A(r), k) < o_N(r)`、かつ `o_A(r) = ψ_{v(r)}(X)`、`X ≠ 0`、`X` は後続でない）から出る。基は `upg(x − 1)` で分ける: C1（`none`）と C2（`some k`）。

`hCntRoot2BumpC_of_star` は、`BumpC1Star`（場合 C1）と `BumpBase SubC2`（場合 C2）から主張を証明する。`bumpC1Star_of_rules` は、2 つの枠の規則 `C1RuleC`・`C1RuleB` と `C1Form` から `BumpC1Star` を証明する。`C1Form` は証明済み（`c1Form_holds`）。`C1RuleC` の行列の部分は証明済み（`c1RuleC_frame`）。すべての `k` についての関係を持つ規則（`C1RuleCA`・`C1RuleBA`）で足りる（`bumpC1Star_of_rulesA`）。

Lean: `ALbB.SubC`, `ALbB.HCntRoot2BumpC` (`V3ALbBMain.lean`); `ALbB.BumpBase`, `ALbB.hCntRoot2Bump_of_base`, `ALbB.hCntRoot2BumpC_of` (`V3ALbBC.lean`); `ALbB.SubC1`, `ALbB.SubC2`, `ALbB.BumpC1Star`, `ALbB.base_c1`, `ALbB.hCntRoot2BumpC_of_star` (`V3ALbBC1.lean`); `ALbB.bumpC1Star_of_rules` (`V3ALbBFlow.lean`); `ALbB.c1Form_holds` (`V3ALbBForm.lean`)

## ツリー

- 🚨 [c1-rules](c1-rules/README-ja.md) — 場合 C1: すべての `k` についての関係を持つ、流れの 2 つの枠の規則（`C1RuleCA`・`C1RuleBA`）
- 🚨 [c2-base](c2-base/README-ja.md) — 場合 C2: 基 `(o, r)` での関係（`BumpBase SubC2`）

依存（子ではない）: [std-has-inv](../../../../../std-has-inv/README-ja.md)

## ポイント

- ここで使う順序保存の残り（どれも `std-has-inv` の葉）: `HDropV3`、`HFrameV3`、すべての標準形の `Inv3V3`、`T2BelowAtV3U2`（`t2-below`）、`HSibColV2`（`sibling-v-le` から）。場合 C1 の `r` の値には、さらに `SeedVFResV3R21`（`t2-seed-frames`）、`T2VRAQNDom`（`vra-qn-dom`）、`T2VRASeedC`（`vra-seed-c`）。
- 測定、基 `BumpBase SubC`（`p5_cbase.py`、`n = 2 … 5`）: 3 つの部分と上界 `o_N(r) < o_A(r)` は例外 0。100 MB より小さい 80 集合の 6,000 個まで: 6,001 件、対 `(A, n)` は 24,004 個。100 MB を超える 6 集合のそれぞれ 100,000 個の標本: 4,658 件、18,632 対。
- 件数: 80 集合で C1 4,982・C2 1,019、大きい 6 集合で C1 4,657・C2 1。
- 構造（上のすべての例で例外 0）: `q` は `A` で上げの的で、topped。`q` へ上げる列は `q − 1`。`o_A(q − 1) = Ω_{v_A(q)}`。`N` では `q` が topped でなくなり、`r` の数える子になる。
- `r` の値: `X_n` を `o_{A[n]}(r)` の引数、`X_1` を `o_{A.take x}(r)` の引数、`V = v(r)`、`s′ = v_N(q)`、`sh = sh V s′` とすると、測定したすべての対で、C1 でも C2 でも `X_n = sh^{n−1}(X_1)`。Lean では C1 について `seed_r_value_CV3`（`V3SeedPF.lean`）がこれである。その仮定 `CRel` は順序保存の残りから出る（`AQS.seedVFResV3R5_of_R21`、欄 `pf.C1`、そのあと `cRel_of`）。C2 には値の定理がない。
- `base_c1`: この値と `X_1 < sh(X_1)`（`c1_strict_holds`）により、C1 の基は `BumpC1Star` から出る。`BumpC1Star` は `A` と `A.take x` だけについての主張である: `X_M ≠ 0`、`X_M` は後続でない、`fsD(X_M, k) ≤ sh^k(X_1)`（`X_M` は `o_A(r)` の引数）。測定: C1 でも C2 でも `fsD(X_M, k) < sh^k(X_1)`（42,636 対）。
- 下界のエンジンは古い鎖には使えない。`q − 1` を通って `(v, q)` に依存する呼び出し（`r` の最後の数える子の部分木の中）は、どの `n` でも `N` で `A.take x` の値を持つ。`k ≥ 2` ではそのどれでも下界が破れる。`r` の新しい引数は、新しく数える子になった `q` から来る。
- 古い鎖の形（`p7_cshape.py`、80 集合の 6,000 個まで）: `q − 1` が `r` の子であることはない。C1 では 4,982 件中 4,709 件で `r` の 3 段下にある（形: `r` の最後の数える子 `c`、その bump の子、そして `q − 1`。`q` は `c` と同じ列を持つ）。2 段下が 243 件、それより下が 30 件。`r` と `x` の間の値の変わる呼び出しは、4,576 件で 7 個。
- 偽の形: `X = X_M` での `fsD(X, k + 1) ≤ sh(fsD(X, k))`（`p6_cchain.py`: C1 で 2,385 件、C2 で 400 件の破れ。最小は `(0,0,0)(1,1,1)(2,1,1)(2,1,0)(1,1,1)(2,1,1)` の `k = 0`）。よって `k` についての帰納法は `fsD` だけでは進まない。
- 測定: `p5_cbase.py`（基と構造）、`p6_cchain.py`（古い鎖に沿った関係）、`p7_cshape.py`（形）。ログ: `p5_cbase_4sets.log`・`p5_cbase_all_cap6000.log`・`p5_cbase_big_cap100000.log`・`p6_cchain_all_cap2000.log`・`p7_cshape_all_cap6000.log`。
