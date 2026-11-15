[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# expand-t0-keeps-inv

型 `t = 0` の展開は不変条件を保ち、値を下げる

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

最後の列が `(a,0,0)`、`a ≠ 0`（`t = 0`、`r = P_0(x)`）で、`n ≥ 2` とする。このとき `N = M[n] = M.take(r) ++ B^n`（`B` = 悪い部分、列 `r … x − 1`。上昇する行はない）は `Inv3V3` を持ち、`eval(N) < eval(M)`。

下の 2 つの入力と、枠の補題、最後の列を除く補題（歩の文脈 `StepCtx3` を通して）から証明済み。

Lean: `ExpOutV3 0` (`V3MainV3.lean`), `T0AtV3` (`V3T0CarrierV3.lean`), `t0_core` (`V3T0M.lean`), `t0_coreG` (`V3T0Bad.lean`)

## ツリー

- 🚨 [t0-absorb](t0-absorb/README-ja.md) — `t = 0` の吸収の入力（`T0AbsWU`）
- 🚨 [t0-seeds](t0-seeds/README-ja.md) — `g = P_0(r)` のまわりの値は `M[n]` で `◁` の意味で下がる（`T0SeedsN`）

依存（子ではない）: [frame-holds](../frame-holds/README-ja.md)、[drop-keeps-inv](../drop-keeps-inv/README-ja.md)

## ポイント

- `N` で枠の形が変わるのは `g = P_0(r)` のまわりだけ: `r` が `g` の数える子なら `o(g)`、`r` が `g` の bump の子なら `v(g)`、`g` が `p = P_0(g)` の bump の子なら `v(p)`。`r` より前のほかの列は、定義の等式が変わらない。
- `N` での値: 中間の写しの根は共通の値 `omid = ψ_{v(r)}(Y0)` を持ち、`o_M(r) = ψ_{v(r)}(Y0 + 1)`。計算の型紙: `t0_core`（`V3T0M.lean` の 380〜560 行）、`t0_S1`（`V3T0F.lean`）、`t0_S2G`（`V3T0G.lean`）、`t0_S3`（`V3T0S3.lean`）、`t0_vals`。
- 例外の形: 最初の写しの根が `g` の数える子でなくなりうるのは、`r − 1` が `r` へ上げ、`M.take x` で `r` が topped のときだけ（`counted_first0G`、`V3T0BadCnt.lean`）。このとき `Y0 = 0`（`t0_y0_zero`、`V3LBT0.lean`）。
- エンジンは、最後の列を除く補題の入力ではなく結論から動かす。特別な族 `Bad2` では、古い残りの入力が偽でも、最後の列を除く補題の結論は成り立つ。
- 全射の側の `t = 0` の下界（`eval-surjective/fsd-lower-bound/lb-t0`）は、`o_N(g)`・`v_N(g)`・`v_N(p)` を具体的に計算している。
