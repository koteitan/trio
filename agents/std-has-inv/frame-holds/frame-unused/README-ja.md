[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# frame-unused

どの定理も読まない 6 欄（`HFrameUnused`）。証明するのでなく `Inv3V3` から外す

状態: 🚨 未証明

## 補題

標準形 `N`（`≠ SRO`、`≠ []`）と、`Cons N σ`・`Rk N rk`・`Good3 N σ` を満たす `σ`・`rk` について:
`TPLoQ N σ rk`・`AbsUW0 N σ rk`・`TrigS0 N σ rk`・`TPLoN N σ`・`AbsDN0 N σ rk`（最後の列の枠 `t = 1`・`q = r` の 5 欄）と
`TP1WLeafG N σ`（`Inv3V3` の欄 `tp1w` を与える）。

`hFrameUnused_of_S`（`V3AFrMain.lean`）は、これを `HFrameUnusedS` と、`frame-leaf` の形の主張 `HFrameLeafPfx` から
証明する。`HFrameUnusedS` は、`TP1WLeafG` の代わりに後続の部分 `TP1WSucc` を持つ。

Lean: `HFrameUnused` (`V3AFrSplit.lean`), `HFrameUnusedS`, `hFrameUnused_of_S` (`V3AFrMain.lean`), `TP1WSucc`,
`tp1WLeafG_of_pfx` (`V3AFrStep.lean`), `TPLoQ` (`WfExQ1.lean`), `AbsUW0`, `TPLoN` (`V3QRFinal4.lean`), `TrigS0`
(`V3TrigSeed.lean`), `AbsDN0` (`WfInvA1.lean`), `TP1WLeafG` (`V3TP1CutG.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- ビルドのどの宣言も、`Inv3V3` の欄 `tploq`・`auw0`・`trigs`・`tplon`・`adn0`・`tp1w` を読まない。Lean で確かめた:
  `../draft_deps3.lean`（緑。コミット済みの `lakefile.toml` の 844 個の root の全部。出力は `../deps3.log`）。最上位の
  2 定理については `../draft_deps.lean`・`../draft_deps2.lean`（`Inv3V3.casesOn`・`Inv3V3.rec` には届かない。原始的な
  射影もない）。これらの欄は作られて渡されるだけである。
- だからこの補題は証明するものではない。欄を `Inv3V3` から外せば消える。その編集は既存のファイルに触るので、ここでは
  行っていない。編集する宣言は [refactor-ja.md](../refactor-ja.md) に挙げた。
- 主張そのものは測った集合の上で成り立っている: 6 つの部分のどれも例外 0（`../cap6000.json`、352,923 個。実例: `tploq`
  386,042、`auw0` 1,121、`trigs` 5,254、`tplon` 22,574、`adn0` 11,596、`TP1WLeafG` の極限の葉 212、後続の葉 0）。
- `tp1WLeafG_of_pfx`: `TP1WLeafG` の極限の部分は、形の主張 `TP1LeafPfx` から出る。`TP1WLeafG` の残りは `TP1WSucc`
  （状態の側が `k` より小さい後続の葉 `Ω_k` はない）で、100 MB 未満の 79 集合の行列の全部で実例が 0 である
  （`../leaf_full_small.json`、5,142,114 個。極限の部分はそこで実例 1,838、例外 0）。100 MB を超える 7 集合の 1,974,273 個
  （`../leaf_big_cap300000.json`）でも実例は 0 である。
- 非標準形の上では（`../struct8.json`、8 列までの、構造の欄を満たす行列の全部）: `tploq`（実例 6,747）・`tplon`（193）・
  `adn0`（62）は例外がない。`trigs` は `Good3` が破れているところで破れる（実例 24,702 のうち 5,236）。`TP1WSucc` は
  `Good3` を満たす行列の上で破れる（実例 29、例外 29）。`Inv3V3` の運ばれる欄をすべて満たす非標準形の上では、
  `TP1WLeafG` の両方の部分が破れる（`../nonstd_leaf2.json`: それぞれ例外 1）。
- これらの欄の以前の強い形は標準形で偽だった: `TPLoWs`（`TPLoQ` に替えた）、`AbsDN`（`AbsDN0` に替えた、
  `WfReM4.not_absDN`）、`AbsUWL`（外した、`WfExQ12`）、制限のない `TrigS`（`TrigS0` に替えた）、`TPLoNAll`
  （`TPLoN` に替えた）。今の形を証明するなら、それらと区別する論法が要る。
