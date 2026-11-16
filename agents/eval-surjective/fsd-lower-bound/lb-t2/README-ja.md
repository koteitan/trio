[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-t2

`t = 2` の、最後の根での下界（`HCntRoot2`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

`A` を標準形（`≠ SRO`、`≠ []`）、最後の列 `x` の型を 2、`eval(A)` の右端の道が後続の引数で終わるとし、`n = k + 2`、`N = A[n]` とする。`Rt` を最後の根（`x` の行 0 の祖先で、列が `(0,0,0)`、それより後に行 0 が 0 の列がないもの）とする。このとき

`fsD(o_A(Rt), k) ≤ o_N(Rt)`。

Lean: `WfCofC3.HCntRoot2` (`WfCofC3.lean`); design note `HCntV2` in the same file。`V3LbT2Asm.lean` で組み立てた: `LbT2Asm.hCntRoot2_of_leaves`（3 つの類の定理から）、`LbT2Asm.hCntRoot2_res`（17 個の順序の残りと、葉 `C1RuleCA`・`C1RuleBA`・`BumpBase SubC2` から）、最上位の定理 `V3Main.SeedPF.translation_surj_res40`（`HCntRoot2` の代わりにこの 3 つの葉を取る全射）

依存（子ではない）: `std-has-inv`（順序の残りを通して）

## ツリー

- ✅ [engine-on-call-set](engine-on-call-set/README-ja.md) — `DepX`・`glueQ` に縛られない、任意の呼び出しの集合についてのエンジン
- 🟡 [lb-t2-cnt](lb-t2-cnt/README-ja.md) — `x` が `q = P_0(x)` の数える子のときの `HCntRoot2`
- 🟡 [lb-t2-bump](lb-t2-bump/README-ja.md) — `x` が `q = P_0(x)` の bump の子のときの `HCntRoot2`
- 🟡 [lb-t2-upg](lb-t2-upg/README-ja.md) — `x − 1` が `x` へ上げるときの `HCntRoot2`

## ポイント

- 全射の側で、順序保存の残り以外の未証明の仮定はこれだけである。
- 測定（`tmp/claude/t2base.py`・`t2chain.py`。4 集合、各 6,000 行列まで、`n = 2, 3`）: `x` は 3 つの類に分かれる。**cnt**（4,311）: `x` は `q = P_0(x)` の数える子。**bump**（1,217）: `x` は `q` の bump の子。**upg**（263）: `x − 1` が `x` へ上げる。子 `lb-t2-cnt`・`lb-t2-bump`・`lb-t2-upg` がこの 3 つの類である。
- 2026-11-16 の状態（2026-11-15 のワークフロー）: どの類も、順序の残りから Lean で証明した（`ALbC.hCntRoot2Cnt_of`、`ALbU.hCntRoot2Upg_holds`、`ALbB.hCntRoot2Bump_of_leavesA`。類 bump には、さらに葉 `c1-rules`・`c2-base` が要る）。`ALbU.hCntRoot2_of_cls` が 3 つの類の主張を `HCntRoot2` にまとめ、`ALbU.cls_exhaustive` が類ですべての場合を尽くすことを示す。組み立ては済んだ（2026-11-16、`V3LbT2Asm.lean`。codex が書き、取りまとめ役が確かめた: `leanman check` exit 0、公理は `propext`・`Classical.choice`・`Quot.sound`）。
- 基はどの類でも `(o, r)`、`r = P_2(x)` である（cnt と upg では `q = r`。bump では `q ≠ r`、`P_0(q) = r`）。以前に測った基、bump の `(v, q)`・`(o, q)` と upg の `(v, x − 1)` は、`n ≥ 4` で偽である。以前の測定は `n = 2, 3` だけだった。最小の例: bump `(0,0,0)(1,1,1)(2,1,1)`、upg `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(2,1,0)(1,1,1)`、`n = 4`。
- 基より上では、依存する呼び出しは 1 本の鎖をなし、エンジン `ALbE.lb_engine_chain'`・`ALbE.lb_chain_fsD` で運ぶ（cnt は以前の `lb_engine_gen` を使う）。エンジンは、変わる呼び出し `D` と鎖 `E` を分ける。`n ≥ 4` では、下界を持たない変わる呼び出しがあるからである。
- `x` 自身では下界は成り立たない。例 `(0,0,0)(1,1,1)`: `o_A(x) = Ω_ω`、`o_N(x) = ψ_1(Ω_n)`。`q` の枠の引き金が `Ω_n` を取り出して、はじめて `fsD` 以上になる。だから基は `x` にはない。
- `N` では列 `x` が `(a,b,1)` から `(a,b,0)` に変わる。だから変化は `o(x)` からだけでなく、`v(x)`（`x − 1` が `x` へ上げるときに読む）と、`x` が `q` の bump の子であることからも入る。`tmp/claude/depbranch.py` は、`t = 2` で `DepX` の外の値の変化を 6,895 件見つけた。
- 後続の点は `v` の中にある。cnt・upg では `v(x) = v(P_1(x)) + ω` の `ω`。bump では `v(q)` の bump の項 `ω^(… + 1)` の中の `+ 1`。
- 基での上界は、`T2BelowResXU2`（`T2BelowAtV3U2` の中身）の種の欄（第 2 の組）の、種 `p = r` での `Lhd z (σ.o r) (ρ.o r)` から取る。3 つの類の証明のすべてがこれを使う。
- 材料: `t = 2` の写しの理論（`V3ExpT2*.lean`・`CopyFacts`・`shf`）。設計 `HCntV2`（行 1 の経路に沿った `v` の `ω` の bump。名前と測定だけで、使っていない）。
- `t = 0` でうまくいった作業の順: 基での具体的な形を測る → 項の補題の候補を総当たりで試す → 項の補題を Lean で → 行列の側 → エンジン。
