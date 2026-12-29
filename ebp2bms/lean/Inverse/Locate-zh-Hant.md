[← Back](../README.md) | [Chinese (Simplified)](Locate-zh-Hans.md) | [Chinese (Traditional)](Locate-zh-Hant.md) | [English](Locate.md) | [Japanese](Locate-ja.md) | [Korean](Locate-ko.md)

# 逆轉換的保證範圍

[秩的證明](../../../rank.md) | [秩相等的區間](Fan-zh-Hant.md) | [搜索示例](LocateExamples.lean)

`Locate.run a fuel` 從 SRO 展開，從頭逐列讀取，比較 ytosk 的值和輸入項。若值過大則展開該前綴，若過小則讀取下一列。列數不足時將複製次數翻倍。中止搜索不意味著不存在原像。

[LocateTerm.lean](LocateTerm.lean) 的 `Hit a D` 表示搜索返回 D 這一命題。若有候選 D，則根據 [LocateBound.lean](LocateBound.lean)，對列數 n，可在 2n(n+1)^2 次內判定。n 為輸出長度。

| 假設 | 已證明的內容 |
|---|---|
| 輸入是標準項且搜索成功 | 輸出是標準矩陣，ytosk 的 Val 等於輸入項。Hit.sound |
| 兩次搜索都成功 | 保持並反映可達關係。Hit.reach。秩的大小關係也一致。Hit.compare_rank |
| 所有較小項均搜索成功 | 項的秩 <= 輸出的秩。[Hit.lower](LocateCover.lean) |
| 所有較小矩陣都在搜索的像中 | 輸出的秩 <= 項的秩。[Hit.upper](LocateCover.lean) |

[accepts](LocateMatrix.lean) 能精確判定除 SRO 外的標準矩陣。
根據 [descent_iff](LocateCut.lean)，對所有標準矩陣從其值往返成功，等價於 ytosk 值的下降性 Desc3。
根據 [total_of_cof](LocateCover.lean)，僅憑 EvalCof 即可推出所有標準項的搜索都成功。

## 全域的剩餘問題

[closed_iff](LocateClosed.lean) 表明，全域目標等價於以下命題。對任意 Hit a D，

1. 對 a 的基本序列的每一項 b，存在 E 使得 Hit b E。
2. 對 D 的每個展開結果 E，存在 b 使得 Hit b E。

將兩者合稱 Closed a D。若均成立，即使對 googology-lean 的實際展開，也能推出多步可達性和共尾性。全域的 Closed 尚未證明。

## 在 SRO 的展開結果上的證明

設 W_x = psi_x(0)，F(k,x) 表示將 W 作用於 x 共 k+1 次再用 psi_0 包裹所得的項。
令 A(k) = SRO[k+1]、B(k,n) = A(k)[n]，方括號表示 ytosk 的展開，包括複製次數 0。
[marker](LocateMarkers.lean) 表明從 A(k) 的值 F(k,W_1) 出發搜索成功。

在 [LocateMarkerSteps.lean](LocateMarkerSteps.lean) 中，將 F(k,W_1) 在 googology-lean 的第 n 個基本序列項算出為對 1 作用 F(k,.) 共 n+1 次所得的項。其原像 I(k,n) 滿足

    B(k,n) < I(k,n) < B(k,n+1)

這裡 < 表示矩陣秩的大小關係。因此無論選取哪個編號，基本序列的一步和矩陣的一步都不一致。googology-lean 的矩陣側第 n 次展開為 B(k,n+1)，故介於 I(k,n) 和 I(k,n+1) 之間。Marker.raw_between 給出兩側的可達性，Marker.closed 給出上述兩個條件。
