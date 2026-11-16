[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# fsd-lower-bound

最後の列への道に沿って `fsD(o_A(c), η) ≤ o_{A[n]}(c)`

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

標準形 `A`（最後の列 `x ≠ (0,0,0)`、型 `t`）と、根から `x` への道の上の列 `c` について:

`fsD(o_A(c), η) ≤ o_{A[n]}(c)`。

`t = 1` では `η = o_{A[n]}(x)`、`t = 0`・`t = 2` では `η = k`、`n = k + 2`。展開での値は、古い値の基本列以上である。

Lean: `HEngPath`, `HCntAtG0`, `HCntStep0`, `HCntRoot2` (`WfCofC3.lean` and the files it imports)

## ツリー

- ✅ [lb-engine](lb-engine/README-ja.md) — 1 つの枠についての項の補題と、上下の組を鎖に沿って運ぶエンジン
- 🟡 [lb-t1](lb-t1/README-ja.md) — `t = 1` の下界（`HEngPath`）
- 🟡 [lb-t0](lb-t0/README-ja.md) — `t = 0` の下界（`HCntAtG0`・`HCntStep0`）
- 🟡 [lb-t2](lb-t2/README-ja.md) — `t = 2` の、最後の根での下界（`HCntRoot2`）

## ポイント

- 上下の組 `fsD(古い値, η) ≤ 新しい値 ≤ 古い値` を、変化に依存する呼び出しの鎖に沿って運ぶ。下界だけでは運べない。上界がないと、引き金のある枠で枠の補題が偽になる（`tmp/claude/lb/test_L1n.py`）。
- 測定した構造（`tmp/claude/lbwalk.py`・`depbranch.py`）: `x` に依存する呼び出しは 1 本の鎖をなす（どの呼び出しも、集合の中の依存はちょうど 1 つ）。鎖のすべての呼び出しで上下の両方が成り立つ。
- 形が変わる最初の枠での上界は、項だけからは出ない（引き金が新しい側にだけ立つ）。順序保存の残りから取る: `t = 1` は `HQRInputsStepV3`、`t = 0` は `T0SeedsN`。
- `η = 0`（`k = 0`）: 下界が狭義でないと、枠の補題は偽になる。運ぶ関係は「`η ≠ 0`、または下界が狭義」（`tmp/claude/lb/test_L1z.py`・`test_L2z.py`）。
- `A[n]` で形が変わる枠は「基」と呼び、具体的に計算する。基より上は、形の変わらない枠を通してエンジンが関係を運ぶ。
- 項の補題は、Lean の前に総当たりで試す（`tmp/claude/lb/`）。ここの枠の補題はすべて先に試した。
