[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# expand-t1-keeps-inv

型 `t = 1` の展開は不変条件を保ち、値を下げる

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

最後の列が `(a,b,0)`、`b ≠ 0`（`t = 1`、`r = P_1(x)`）で、`n ≥ 2` とする。このとき `N = M[n]`（写しの行 0 は `e0(x) − e0(r)` ずつ上昇）は `Inv3V3` を持ち、`eval(N) < eval(M)`。

下の 2 つの入力と、枠の補題、最後の列を除く補題（歩の文脈 `StepCtx3` を通して）から、`expOut1_of_step_inputs` で証明済み。

Lean: `ExpOutV3 1`, `expOut1_of_step_inputs` (`V3QRStepV3.lean`), `qr_engineDQ2` (`WfQrL16.lean`), `t1_core`, `shift_step` (`WfCofH2.lean`), `true_glue_eq` (`WfQrL18.lean`)

## ツリー

- 🚨 [t1-qr-inputs](t1-qr-inputs/README-ja.md) — `t = 1`・`q = r` の局所の入力（`HQRInputsStepV3`）
- 🚨 [t1-qn-inputs](t1-qn-inputs/README-ja.md) — `t = 1`・`q ≠ r` の局所の入力（`HQNInputsV3`）

依存（子ではない）: [frame-holds](../frame-holds/README-ja.md)、[drop-keeps-inv](../drop-keeps-inv/README-ja.md)

## ポイント

- 場合分けは `q = P_0(x)` について: `q = r` か `q ≠ r`。
- `M[n]` を、1 つ前の展開の葉を取り替えたものとして扱う: `o_{M[n]}(x) = o_{M[n−1]}(r)`（`true_glue_eq`・`shift_step`）。葉は `o_M(x) = Ω_{v(r)+1}`（`o_last_t1`）。
- エンジンは、`o(x)` に依存する呼び出し（`DepX`）に沿って、順位の帰納法で関係を運ぶ。形の補題は `hOS_t1`・`dv_shape`。
- `q = r`・`L = 1` の強い吸収（`T1UpgQRV2`）は偽で、外してある。
