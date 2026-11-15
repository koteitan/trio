[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# right-path

`eval(A)` の右端の道は、最後の列に届く列の道に従う

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

`EvalFSNZ 2` の葉のうち、証明済みの組:

- `RPType`: 値 `eval(A)` の右端の道が後続の引数で終わることと、最後の列の型が 1 でないことは同値
- `HDiagLoc`・`HDiagStep`: `t = 1` の対角の点の位置と、道に沿った親への伝わり（`HDiagStepBumpTop`・`HDiagBumpArgNe` を経由）
- `HGood3`・`HRootSP`: すべての標準形の `Inv3V3` から得る

Lean: `ColStep` (`V3RPReach.lean`), `colPath_value` (`V3RPProof.lean`), `colReach_of_endAt`, `topped_upgrade_pred` (`V3RPReachProof.lean`), `V3RPType.lean`, `V3DiagStepBumpTop.lean`, `V3DiagLoc.lean`, `V3DiagBumpArg.lean`, `V3DiagBumpArgProof.lean`, `V3InvRes.lean`

## ツリー

子はない。この補題は葉である。

依存（子ではない）: [std-has-inv](../../std-has-inv/README-ja.md)

## ポイント

- このディレクトリに作業は残っていない。`HGood3`・`HRootSP` の証明はすべての標準形の `Inv3V3` を使うので、未証明の仮定は `std-has-inv` の葉である。
- 列の道: `o(i)` は `i` の最後の数える子の `o` へ進む。数える子がなければ `v(i)` へ進む。`v(i)` は、`i` の行 1 が 0 なら止まる。行 2 が 0 で `i` が上げないなら止まる（`v = V + 1`）。`i` が `k` へ上げるなら `v(k)` へ進む。行 2 が 1 なら最後の bump の子の最後の子の `o` へ進む。
- 最後の根の `o` から始めると、測ったすべての場合（約 11.5 万件）で道は `x` に届く。止まり方は、`t = 0` で `v(x) = 0`、`t = 1` で `v(x) = V + 1`、`t = 2` で `ω^1` か `ω^0`。
- `t = 1` では道はいつも `o(x) = Ω_{V+1}` に届き、後続の引数を通らない。`t = 0`・`t = 2` ではいつも後続の引数で止まる。
- 構造の到達は、部分木の大きさの帰納法で証明した。鍵の事実: 上げられた topped な列は、直前の列から上げられる（`topped_upgrade_pred`）。
- 見つかった偽の主張: `r` の bump の祖先 `d` で `v(r) < v(d)`（例外 5,365 件）。「`o(r)` の引数は祖先の引数の部分項」（例外 22,139 件）。共終数 `ω` の上への伝わりの一般の形（`frame_argument_cof_counterexample`）。
- 測定: `tmp/claude/rightpath.py`・`rightpath_step.py`・`colwalk.py`・`diagloc.py`・`diagstep_bump.py`。
