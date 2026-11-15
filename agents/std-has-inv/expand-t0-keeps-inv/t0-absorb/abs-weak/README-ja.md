[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# abs-weak

落とす側の吸収が破れる列で: `M[n]` での `AbsAt` か 2 つの形のどちらか、かつ悪い列の親は bump の子でない（`T0AbsWeakRes`・`T0NotBumpKid`）

状態: 🚨 未証明

## 補題

型 `t = 0` の歩で、`τ` が `T = M.take x` の付値、`n ≥ 2`、`σ` が `N = M[n]` の付値とする:

- `T0AbsWeakRes`: bump 型の列 `i < r` で落とす側の吸収が破れる（`v(P_1 i)` の加数 `q` で `W_T(i) ≤ q < W_M(i)` なのに `q ◁ W_M(i)` でないものがある）とき、`AbsAt M N i` か `BadAbsShape M N ρ σ i` か `UpgAbsShape M N ρ σ i`
- `T0NotBumpKid`: `NotBumpKidXU M N r ρ σ` — `i` が悪い集合 `BdXU` に入る（吸収 `AbsAt M N i` が破れて形が成り立つ、または上げの形のそういう列に `i` が上げを持つ）なら、`i` の親は bump の子でない

Lean: `T0AbsWeakRes`, `T0NotBumpKid`, `AbsDropAt` (`V3AT0Abs.lean`), `T0AbsWeakRes2`, `weak_of_absDrop_fail`, `hAbsU_of2` (`V3AT0AbsWeak.lean`), `BadAbsShape` (`WfAbsWEta.lean`), `UpgAbsShape`, `BdXU`, `NotBumpKidXU` (`V3AbsUpgShape.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- どちらの主張も `T0AbsWU` の 2 つの欄から出る。その 2 欄は 86 集合すべてで失敗 0 と測定されている（親を見よ）。`T0AbsWeakRes` は第 1 欄を落とす側が破れる列に制限したもの、`T0NotBumpKid` は第 2 欄そのもの。
- 前件が成り立つ回数（`../absorb.py`、16 集合、各 3,000 行列まで、13,048 歩）: 落とす側の吸収が破れる列は 9 個（`n = 2, 3` で 18 件）で、`t0-seeds` の種の列は 1 つもない。14 件では `AbsAt M N i` が成り立ち `BadAbsShape` も成り立つ。2 件では `AbsAt` が成り立ち `UpgAbsShape` が成り立つ。2 件では `AbsAt` が破れ `BadAbsShape` が成り立つ。`NotBumpKidXU` は 2 件で、どちらも成り立つ。
- 多くの件では、破れる加数は `W_N(i)` より小さく、`AbsAt` の窓は空になる: 落とす側が破れていても `AbsAt` は成り立つ。
- 86 集合すべてで、`t = 0` で `AbsAt M N i` が破れるのは 2 件（39 列と 38 列の行列、`n = 2`。`tmp/codex/inv3v3_inputs_full_20261101.jsonl`）。どちらも破れる列 `i` は `g = P_0(r)` の 2 段上: `i` の bump の子が `g` の親。落とす側が破れる最小の行列（37 列）: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,2,1)(8,2,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,1)(11,2,0)(9,2,1)(10,2,1)(11,1,0)(12,1,0)(12,0,0)(13,1,1)(14,1,1)(10,2,0)(11,3,1)(12,3,1)(13,1,0)(14,1,0)(15,0,0)`、`i = 32`。
- そういう列で落とす補題の入力が与えるもの。Lean で証明済み（`weak_of_absDrop_fail`）: `HDropInputsV3` の欄 `ab`（`BumpAbsCB2`。`t = 0` では `v(x) = 0` なのでその側条件は成り立つ）には 2 つの選択肢がある。落とす側の吸収か、`i` での `PV2` の弱い道。だから落とす側が破れる所では `WkVA (v_T(i)) (v_M(i))` と `WCSP2 M ρ i (v_T(i))` が成り立ち、`i` は `M` で数える子を持たない（`CL M i = []`: `CntX` のほかの選択肢は `i = x − 1` を要するか、数える子として `x` だけを許し、`x` は `r` の子である）。最後の事実は 2 つの形に共通の 1 欄。形のほかの欄は導けていない。`T0AbsWeakRes2` は `T0AbsWeakRes` にこの 3 つの事実を前件として足したもので、`hAbsU_of2` は `HDropInputsV3`・`T0BumpMono`・`T0AbsWeakRes2`・`T0NotBumpKid` から `hAbsU` を証明する。
- 調べていないこと: これらの列で形が成り立つ理由、`NotBumpKidXU` が構造だけの事実かどうか。
