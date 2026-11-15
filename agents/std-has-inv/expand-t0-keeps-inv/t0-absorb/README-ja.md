[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t0-absorb

`t = 0` の吸収の入力（`T0AbsWU`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

型 `t = 0` の歩で、`n ≥ 2`、`N = M[n]` の付値 `σ` について:

- `AbsWNxU M N r ρ σ`: bump 型の列 `i < r`（行 1・2 が 0 でない）ごとに、吸収 `AbsAt M N i` が成り立つか、行列が悪い形 `BadAbsShape` を持つか、上げの形 `UpgAbsShape` を持つ
- `NotBumpKidXU M N r ρ σ`: 悪い列の親は bump の子でない

`AbsAt M N i`: `v(P_1 i)` の加数 `q` で `ω² ≤ q`、`W_N(i) ≤ q < W_M(i)` のものは `q ◁ W_M(i)` を満たす（`W` は bump の項 `bumpW`）。

`translation_order_res30` の仮定 `hAbsU` は、その型のまま、未証明の 2 つの子から証明してある（`hAbsU_of_mono_weak`）。第 2 欄はそのまま証明済み。

Lean: `T0AbsWU` (`V3T0AbsUpg.lean`), `AbsWNxU`, `NotBumpKidXU`, `UpgAbsShape`, `BdXU` (`V3AbsUpgShape.lean`), `AbsAt`, `BadAbsShape` (`WfAbsWEta.lean`), `AbsDropAt`, `absAt_of_drop_mono`, `t0AbsWU_of`, `hAbsU_of` (`V3AT0Abs.lean`), `hAbsU_of_oMono` (`V3AT0BumpMono.lean`), `hAbsU_of2` (`V3AT0AbsWeak.lean`), `notBumpKidXU_struct`, `hAbsU_of_mono_weak`, `hAbsU_of3` (`V3AT0NotBump.lean`)

## ツリー

- 🚨 [bump-mono](bump-mono/README-ja.md) — `r` より前の bump 型の列の bump の項は `M.take x` から `M[n]` で減らない（`T0BumpMono`）
- 🚨 [abs-weak](abs-weak/README-ja.md) — 落とす側の吸収が破れる列で: `M[n]` での `AbsAt` か 2 つの形のどちらか（`T0AbsWeakRes`）
- ✅ [not-bump-kid](not-bump-kid/README-ja.md) — 悪い列の親は bump の子でない（`NotBumpKidXU`、`notBumpKidXU_struct`）

## ポイント

- 欄と、それを使う場所。第 1 欄（`AbsWNxU`）は `bdxu_absX` を通して、依存のエンジン `t0_dep_lhdU`（`V3T0DepAbsU.lean`）・`t0_dep_otSU0`（`V3T0DepAbsUOT.lean`）の仮定 `hAbsX`（`AbsAt` か悪い集合 `BdXU`）になる。これらは `t0_coreG2U`（`V3T0CoreAbsU.lean`）・`t0_otdG2U`（`V3T0OTDAbsU.lean`）・`t0_otdG2U0`（`V3T0OTDAbsU0.lean`）で呼ばれる。第 2 欄（`NotBumpKidXU`）はその仮定 `hBdK` で、悪い列が bump の子の子である所で使う。
- 今の形は `tmp/codex/inv3v3_upg_inputs_audit_20261103.py` が 86 集合すべてで測定している（厳密な `◁`、`n = 2, 3`）: 5,399,094 歩、列の場合 42,297,198 件。`AbsAt` は 42,297,196 件で成り立つ。残りの 2 件では `BadAbsShape` が成り立つ。`t = 0` では `UpgAbsShape` は一度も要らない。`NotBumpKidXU` は 2 件で、どちらも成り立つ。
- 帰着の方法（`V3AT0Abs.lean`）。`T = M.take x`、付値 `τ`。落とす側の吸収 `AbsDropAt M x ρ τ i`: `v(P_1 i)` の加数 `q` で `W_T(i) ≤ q < W_M(i)` のものは `q ◁ W_M(i)` を満たす。`W_T(i) ≤ W_N(i)` なら、`AbsAt` の窓 `[W_N, W_M)` は落とす側の窓 `[W_T, W_M)` の中にあるので、`AbsDropAt` から `AbsAt M N i` が出る（`absAt_of_drop_mono`）。残るのは単調性（`bump-mono`）と、`AbsDropAt` が破れる列（`abs-weak`）。第 2 欄 `NotBumpKidXU` は標準形の構造から出る（`not-bump-kid`）。
- 測定（`absorb.py`、100 MB 未満の 79 集合、各 10,000 行列まで、534,616 行列、112,654 歩、`n = 2, 3`、厳密な `◁`。ログ `absorb_cap10000.log`。16 集合で各 3,000 行列までの先行の測定は `absorb_cap3000.log`）: `W_T(i) ≤ W_N(i)` は列の事例 2,449,888 件すべてで成り立つ。落とす側の窓が空でない列は 54 個で、そのうち 23 個で `AbsDropAt` が破れる。`AbsAt` の窓が空でないのは 4 件（2 件は `t0-seeds` の種の列で、`AbsAt` は成り立つ。残りの 2 件では `AbsAt` が破れ、`BadAbsShape` が成り立つ）。
- 強い形は標準形で偽: 強い吸収 `BumpAbsLo`、上げでの強い吸収 `T0UpgAbsV2`（生成集合 `std_a`・`std_b` に失敗がある。偽になる形は `r = x − 1`）、`r` より前のすべての列での `AbsWN`（39 列、`V3T0AbsFalse.lean`）。今の形は「悪い形」「上げの形」という選択肢を持つ。
- 同じ組 `AbsWNxU`・`NotBumpKidXU` は `t = 2` にも現れる（`expand-t2-keeps-inv/t2-below`）。補題 `AbsDropAt`・`absAt_of_drop_mono`・`bumpW_prefix_le`（`V3AT0SeedMono.lean`）は歩の型によらない。
- 以前の鎖でも `t = 0` の吸収は同じやり方で、落とす側（`absWN_take_t0`）と残り `HBumpExt`（`V3BumpExt.lean`: 標準形の接頭辞に沿って bump の項は減らない）から出していた。`T0BumpMono` は `M.take x` と `M[n]` についてのその場合。
- 組み立てのための型の確認: `../t0-seeds/draft_check_forms.lean`（緑）が、`hm : T0AtV3 T0BumpMono`・`hw : T0AtV3 T0AbsWeakRes2` として `translation_order_res30` を `hAbsU_of3 hDI hm hw` に適用している。
