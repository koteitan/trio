[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# std-has-inv

標準形 `M`（`≠ SRO`、`≠ []`）は値の不変条件 `Inv3V3` を持ち、`eval(M[n]) < eval(M)`

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

標準形 `M`（`M ≠ SRO`、`M ≠ []`）には `Inv3V3 M ρ rk` となる `ρ`・`rk` がある。本当の展開（`n ≥ 2`、最後の列 `≠ (0,0,0)`）では、`Inv3V3 (M[n]) σ rkN` かつ `root (M[n]) σ < root M ρ` となる `σ`・`rkN` がある。

`inv3V3_res30` は、前半を順序保存の残り 17 個から証明している。その 17 個が、この部分木の未証明の葉である。

Lean: `inv3V3_all`, `ExpOutV3`, `StepCtx3`, `ctx3` (`V3MainV3.lean`), `Inv3V3` (`WfExQ1.lean`), `inv3V3_res30` (`V3InvRes.lean`)

## ツリー

- ✅ [base-has-inv](base-has-inv/README-ja.md) — `SRO[n]` は不変条件を持つ
- ⬜ [frame-holds](frame-holds/README-ja.md) — 最後の列の枠の欄と葉の条件が、すべての標準形で成り立つ（`HFrameV3`）
- ⬜ [drop-keeps-inv](drop-keeps-inv/README-ja.md) — 最後の列を除く補題の入力が、すべての標準形の最後の列で成り立つ（`HDropInputsV3`）
- 🟡 [expand-t0-keeps-inv](expand-t0-keeps-inv/README-ja.md) — 型 `t = 0` の展開は不変条件を保ち、値を下げる
- 🟡 [expand-t1-keeps-inv](expand-t1-keeps-inv/README-ja.md) — 型 `t = 1` の展開は不変条件を保ち、値を下げる
- 🟡 [expand-t2-keeps-inv](expand-t2-keeps-inv/README-ja.md) — 型 `t = 2` の展開は不変条件を保ち、値を下げる

## ポイント

- 証明は `Std.exp` についての帰納法（`inv3V3_all`）。入力は `HDropV3`・`HFrameV3` と、`t = 0, 1, 2` の `ExpOutV3 t`。このディレクトリの子は、これらの入力と基底である。
- `M[0]`・`M[1]` と、最後の列が `(0,0,0)` の場合は `M` の接頭辞になる。これは `prefix_inv`（最後の列を除く補題と枠の補題から）で扱っている。
- 1 歩の入力は `StepCtx3 M ρ rk`（`Inv3V3` を持つ標準形 `M` と、その接頭辞の標準の付値）。1 歩の出力は `ExpOutV3 t`。
- `Inv3V3` の欄: `cons`、`good`（`Good3`: 値が標準形で、数える兄弟の `o` が減る）、`rank`、`vs`（`VSmallF`）、`fc`（`FrameClosed`）、`fo`（`FrameOT`）、`kd`、`td`、`ph`（`PH3cG`）、`fc3`、`vra`（`VSmallRAll`）、`adsx`、`aus`、`tp1`、`tplosx`、`tp1w`。
- 行列の構造だけの不変条件からは `Good3` は出ない。非標準形で破れる例がある。値の不変条件を帰納法で運ぶ必要がある。
- 以前の束 `Inv3V`・`Inv3V2` には偽の欄があった。欄を足す・変える前に、すべての集合で測る。伸ばした集合（1 列足したもの、形を接いだもの、展開した集合の `t = 2` の伸ばし）も含める。基本の集合で成り立ち、そこで偽だった欄が複数ある。
- 測定用の集合: `tmp/codex/inv3v3_inputs_sets_20261101.json` に 86 集合の一覧がある（SRO 未満の標準形 約 1970 万個）。`.pkl` は git に入れていない。
- 17 個の残りは、それぞれ、またはその以前の強い形が、これらの集合で失敗 0 と測定されている。Lean で証明したものはない。
