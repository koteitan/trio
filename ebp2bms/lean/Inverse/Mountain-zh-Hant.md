[← Back](../README.md) | [Chinese (Simplified)](Mountain-zh-Hans.md) | [Chinese (Traditional)](Mountain-zh-Hant.md) | [English](Mountain.md) | [Japanese](Mountain-ja.md) | [Korean](Mountain-ko.md)

# 第三個分量為 1 的列連續出現的情形

[證明思路](../../../rank.md) | [上一區間](Normal-zh-Hant.md) | [計算實例](ParadeExamples.lean)

設 w 為最小的無窮序數，W_a = psi_a(0)。P 表示 (000)(111)。
對從 0 到下列各上端點（含兩端）的區間，逆映射、秩的一致性、共尾性和搜索的正確性都已在 Lean 中證明。
不假設全域的下降性或共尾性。

| 上端點 | 矩陣 | 逆映射 |
|---|---|---|
| psi_0(W_w + W_2) | P (110)(221)(220) | [Badge.segment](BadgeCut.lean) |
| psi_0(W_w + W_w) | P (111) | [Mountain.segment](MountainCut.lean) |
| psi_0(psi_w(1)) | P (200) | [Parade.segment](ParadeCut.lean) |

[ParadeCut.lean](ParadeCut.lean) 的 run_iff 用 ytosk 的 Val 刻畫計算結果。
rank_val 表明 googology-lean 的 bmsAllL 2 的秩等於 Term.val。
search_iff 表明從 SRO 出發的搜索只要次數充分多就得到相同結果。

## 展開末尾的標記

記 (000) 後接 k 個 (111) 所得的矩陣為 M(k)。P (200) 的第 k 次展開即為 M(k)。
[Parade.run_line](ParadeCut.lean) 對任意自然數 k 證明 psi_0(W_w * k) 的原像為 M(k)。
k = 0 時為 (000)。

例如，以複製次數 3 展開 M(3) 得到以下矩陣。

```text
(000)(111)(111) (110)(221)(221) (220)(331)(331)
```

[Tags.lean](Tags.lean) 處理有限下標父列正下方的 (221)、(331) 等標記。
相同深度處排列的 k 個標記的貢獻為 W_w * k。
[Flights.lean](Flights.lean) 的 expand_band 計算父列與標記的複製，trail_run 跟蹤其規範化過程。
上例的值為 psi_0(W_w * 2 + psi_2(W_w * 2))。

## 與基本序列的比較

展開最後一個標記不一定得到對應項的基本序列本身。
考慮在上例中刪去末尾兩個 (331) 所得的以下矩陣。

```text
(000)(111)(111) (110)(221)(221) (220)
```

此矩陣的值為 psi_0(W_w * 2 + W_2)，與 M(3) 對應項的基本序列的第 2 項相同。
在矩陣側，它以複製次數為 2 的展開為前綴，且是複製次數為 3 的展開的前綴。

[MountainWall.lean](MountainWall.lean) 的 between_trail 和 trail_piece 對一般的深度與複製次數構造這一中間矩陣。
Wall.up 表明經過父列處的規範化後仍保持與基本序列的對應。
[MountainRoot.lean](MountainRoot.lean) 的 Wall.solve 利用中間矩陣在矩陣側和項側都證明瞭共尾性。
因此中間的所有標準矩陣也可用歸納法處理。

全域證明中的剩餘情形匯總於 [Gaps.complete_above_parade](ParadeGaps.lean)。
