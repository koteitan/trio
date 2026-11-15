[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# expand-t2-keeps-inv

型 `t = 2` の展開は不変条件を保ち、値を下げる

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

最後の列が `(a,b,1)`（`t = 2`、`r = P_2(x)`）で、`n ≥ 2` とする。このとき `N = M[n]`（写しの行 0・1 は `e0(x) − e0(r)`・`e1(x) − e1(r)` ずつ上昇）は `Inv3V3` を持ち、`eval(N) < eval(M)`。

型 `t = 2` の歩で述べた 11 個の残り（`T2AtV3`）と、枠の補題、最後の列を除く補題（歩の文脈 `StepCtx3` を通して）から証明済み。11 個の残りは下の子にまとめてある。

Lean: `ExpOutV3 2` (`V3MainV3.lean`), `T2AtV3` (`V3TranslationInputsV3.lean`), `CopyFacts` (`V3ExpT2CF.lean`)

## ツリー

- 🚨 [t2-below](t2-below/README-ja.md) — `M[n]` の `x` より前の種の列（`T2BelowAtV3U2`）
- 🟡 [t2-seed-frames](t2-seed-frames/README-ja.md) — すべての `M[n]` での種の列の枠（`SeedVFResV3R21`）
- 🚨 [c2-kids](c2-kids/README-ja.md) — C2 の場合: `M[n]` での `r` の数える子の値（`C2Kids6`）
- 🚨 [c2-root-rel](c2-root-rel/README-ja.md) — C2 の場合: すべての数える子から作る `o(r)` の引数は増えない（`T2C2RootRel4`）
- 🚨 [sibling-v-le](sibling-v-le/README-ja.md) — 隣り合う同じ列の兄弟 `u < w` で `v(w) ≤ v(u)`（`HSibColV3`）
- 🟡 [t2-copy-frames](t2-copy-frames/README-ja.md) — `M[n]` の写しの枠が成分の条件を満たす

依存（子ではない）: [frame-holds](../frame-holds/README-ja.md)、[drop-keeps-inv](../drop-keeps-inv/README-ja.md)

## ポイント

- 種の場合分けは、`q = P_0(x)` と `r` の数える子 `CL M r` による: **qr** — `q = r` で、`x` へ上げる列がない（`CL M r = Lc ++ [x]`）。**sv** — `q = r` で、`x − 1` が `x` へ上げる。**qn** — `q ≠ r` で、`q` は `r` の最後の数える子（`CL M r = Lc ++ [q]`）。**C** — `q ≠ r` で、`q` は `r` の最後の数える子でない。**C2** は、C のうち `upg M (x − 1) = some k` の場合。種の列 `p` は、`q = r` なら `r`、そうでなければ `P_0(q)`（`T2Seed`）。
- 写しの値: 守られた写しの列は `v_N(i + L) = shf V V′ (v_P(i))`。ここで `P = M[n − 1]`、`V = v_P(r)`、`V′ = v_N(r + L)`。守られない写しの列は値が変わらない（`CopyFacts`）。`sh V V′`・`shf V V′` は項のシフト（古いメモでは `σ` と書いている）。
- 種の証明済みの部分: sv の場合の狭義の増加（`t2SVStrict_holds`）と C1 の場合の狭義の増加（`c1_strict_holds`）。変わる呼び出しの集合 `ChgX` に沿った帰納法による（`flow_sib2`・`flow_top2`・`chg_struct`・`no_anc_upg`）。`c0` が topped のときの `decP`。形の補題 `decPColEq_holds`（隣り合う兄弟は同じ列）。
- ここで見つかった偽の形: `FDsh`（項だけの主張。`FDCut.not_FDsh`）、`ClSh`、`RwClosed`（弱い `RwClosedL` で足りる）、`T2SeedCNext`、強い `T2UpgAbs`、古い `T2SeedQNDom` の第 1 欄、`T2SeedCDom1`、`T2VAncStep`・`HVAncStd`（形を接いだ行列で偽）。
- 残りを帰納法で運ぶ前に、それを使う場所を見る。残り `HRwClL` は、証明せずに、使う側 2 か所を置き換えて消えた。
