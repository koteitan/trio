[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# frame-holds

最後の列の枠の欄と葉の条件が、すべての標準形で成り立つ（`HFrameV3`）

状態: ⬜ 未証明

## 補題

標準形 `N`（`≠ SRO`、`≠ []`）と、`Cons N σ`・`Rk N rk`・`Good3 N σ` を満たす `σ`・`rk` について:

- `FrameV3 N σ rk`: 最後の列の枠の欄
- `TP1LeafG N σ`: 切り口の極限の葉の条件（`s < fsD(k, η)`）
- `TP1WLeafG N σ`: 後続の葉がないことと、極限の葉の条件

Lean: `HFrameV3`, `FrameV3` (`WfExQ2.lean`), `TP1LeafG`, `TP1WLeafG` (`V3TP1CutG.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- すべての標準形についての主張で、帰納法の 1 歩に結びついていない。最後の列を除く歩と、3 つの展開の歩のすべてが使う（`ctx3`・`expOut1_of_step_inputs`）。
- 以前の残り `HFrameV2`（最後の列の枠の 10 欄）と `HLeafV2` の新しい形である。以前の形のための測定: `tools/probe_hframe.py`・`tools/probe_frame7.py`・`tools/probe_leafg.py`。
- 今の形では調べていない。次の一歩（未着手）: 今の形を欄ごとに測り、`N` 自身の `Inv3V3` から出る欄と、`N` の履歴が要る欄を分ける。
