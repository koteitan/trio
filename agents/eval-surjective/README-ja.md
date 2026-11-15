[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# eval-surjective

極限より下の標準形の項は、ある標準形 `B` の `eval(B)` である

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

`t` が標準形の項で、ある `n` で `t < eval(SRO[n])` ならば、`eval(B) = t` となる標準形 `B ≠ SRO` がある。

`translation_surj_res39` は、これを順序保存の残り 17 個と、もう 1 つの仮定 `WfCofC3.HCntRoot2` から証明している。

Lean: `translation_surj_res39` (`V3LBT0B.lean`), `surj_of_evalFSNZ`, `EvalFSNZ` (`WfCof.lean`), `evalFSNZ2_of_parts` (`WfCofL2.lean`), `surj_of_C5` (`WfCofC5.lean`), `desc3_of_order` (`V3SurjLeaves.lean`), `inv3V3_res30` (`V3InvRes.lean`)

## ツリー

- 🟡 [right-path](right-path/README-ja.md) — `eval(A)` の右端の道は、最後の列に届く列の道に従う
- 🟡 [fsd-lower-bound](fsd-lower-bound/README-ja.md) — 最後の列への道に沿って `fsD(o_A(c), η) ≤ o_{A[n]}(c)`

依存（子ではない）: [std-has-inv](../std-has-inv/README-ja.md)、[eval-order-preserving](../eval-order-preserving/README-ja.md)

## ポイント

- 方法: 全射は共終性から出る。`surj_of_evalFSNZ` は、`Desc3` と `EvalFSNZ c`（最後の列が `(0,0,0)` でない標準形 `A` で `fs(eval(A), k) ≤ eval(A[k + c])`）から全射を出す。`c = 2` で使う。
- `EvalFSNZ 2` は葉から組み立てる（`evalFSNZ2_of_parts`・`surj_of_C5`）。2026-11-14 の時点で葉は 10 個だった。値の道についての葉は証明済み（`right-path`）。展開した値の下界についての葉は、`t = 0`・`t = 1` が証明済みで、`t = 2` が未証明（`fsd-lower-bound`）。
- `Desc3` は順序保存から得る（`desc3_of_order`）。すべての標準形の `Inv3V3` は `inv3V3_res30` から得る。だから順序保存の残り 17 個は、ここでも仮定である。
- 最上位の定理は 1 歩ごとに名前を変えた: `translation_surj_res30L`（葉 10 個）… `res36`（葉 4 個）→ `res37`（`t = 1` を証明）→ `res38`・`res39`（`t = 0` を証明）。
