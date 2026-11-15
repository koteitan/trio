[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# frame-unused

どの定理も読まない 6 欄（`HFrameUnused`）。証明するのでなく `Inv3V3` から外す

状態: 🚨 未証明

## 補題

標準形 `N`（`≠ SRO`、`≠ []`）と、`Cons N σ`・`Rk N rk`・`Good3 N σ` を満たす `σ`・`rk` について:
`TPLoQ N σ rk`・`AbsUW0 N σ rk`・`TrigS0 N σ rk`・`TPLoN N σ`・`AbsDN0 N σ rk`（最後の列の枠 `t = 1`・`q = r` の 5 欄）と
`TP1WLeafG N σ`（`Inv3V3` の欄 `tp1w` を与える）。

Lean: `HFrameUnused` (`V3AFrSplit.lean`), `TPLoQ` (`WfExQ1.lean`), `AbsUW0`, `TPLoN` (`V3QRFinal4.lean`),
`TrigS0` (`V3TrigSeed.lean`), `AbsDN0` (`WfInvA1.lean`), `TP1WLeafG` (`V3TP1CutG.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 最上位の 2 定理より下のどの定理も、`Inv3V3` の欄 `tploq`・`auw0`・`trigs`・`tplon`・`adn0`・`tp1w` を読まない。
  Lean で確かめた: `../draft_deps.lean`・`../draft_deps2.lean`（緑。射影は `translation_order_res30`・
  `translation_surj_res39` から届かない。`Inv3V3.casesOn`・`Inv3V3.rec` にも届かない。原始的な射影もない）。
  これらの欄は作られて渡されるだけである。
- だからこの補題は証明するものではない。6 欄を `Inv3V3` から外せば消える。その編集は既存のファイルに触るので、
  このディレクトリでは行っていない。触る場所（grep）:
  - `WfExQ1.lean`: 構造体 `Inv3V3` と、橋 `Inv3V2A.toV3`・`Inv3V2.toV3`。
  - `WfExQ2.lean`: 構造体 `FrameV3`（`tploq`・`auw0`・`trigs`・`tplon`・`adn0` を外す）、`inv3V3_of_parts`
    （引数 `hTPW` を外す）、`FrameAtN` と `HFrameV3`（`TP1WLeafG` を外す）、`expStepQ_V3`。
  - `inv3V3_of_parts` を呼ぶ場所。どれも `obtain ⟨F, hTP, hTPW⟩` の後にある: `V3EngineV3.lean:61`、
    `V3TakeV3.lean:51`（`take_inv`・`last_inv` も）、`V3T2CarrierV3.lean:62`、`V3T2CarrierV3U.lean:63`、
    `WfExQ7.lean:55`、`WfExQ8.lean:235`、`WfExQ10.lean:240`、`WfExQ11.lean:271`、`V3AT1QnInn.lean:159`。
  - `V3AFrSplit.lean`: `HFrameUnused` と、`hFrameV3_of_parts` での使用。
- 主張そのものは測った集合の上で成り立っている: 6 つの部分のどれも例外 0（親ディレクトリの上限つきの測定、
  352,923 個。実例: `tploq` 386,042、`auw0` 1,121、`trigs` 5,254、`tplon` 22,574、`adn0` 11,596、`TP1WLeafG` の
  極限の葉 212、後続の葉 0）。
- これらの欄の以前の強い形は標準形で偽だった: `TPLoWs`（`TPLoQ` に替えた）、`AbsDN`（`AbsDN0` に替えた、
  `WfReM4.not_absDN`）、`AbsUWL`（外した、`WfExQ12`）、制限のない `TrigS`（`TrigS0` に替えた）、`TPLoNAll`
  （`TPLoN` に替えた）。今の形を証明するなら、それらと区別する論法が要る。
- `tp1WLeafG_of_pfx`（`V3AFrStep.lean`）: `TP1WLeafG` の極限の部分は、`frame-leaf` の形の主張 `TP1LeafPfx` から出る。
  `TP1WLeafG` の残りは後続の部分 `TP1WSucc`（状態の側が `k` より小さい後続の葉 `Ω_k` はない）で、測った標準形の上では
  実例が 0 である。`Good3` を満たす非標準形の上では破れる（`../struct8.json`: 実例 29、例外 29）。
