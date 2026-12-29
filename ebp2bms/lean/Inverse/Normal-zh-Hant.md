[← Back](../README.md) | [Chinese (Simplified)](Normal-zh-Hans.md) | [Chinese (Traditional)](Normal-zh-Hant.md) | [English](Normal.md) | [Japanese](Normal-ja.md) | [Korean](Normal-ko.md)

# 涉及規範化的有限下標分支與秩保持性

[秩的證明思路](../../../rank.md) | [上一區間](Levels-zh-Hant.md) | [運行示例](NormalExamples.lean)

這裡 w 表示最小的無窮序數，W_a 表示 psi_a(0)。
令 P = (000)(111)，V(x) = psi_0(W_w + psi_1(x))。

## 可使用逆映射的區間

| 上端點 | 對應矩陣 | 逆映射 |
|---|---|---|
| V(W_3 + W_1) | P (110)(220)(330)(210) | [After.segment](AfterCut.lean) |
| V(W_w) | P (110)(221) | [Ridge.segment](RidgeCut.lean) |

對從 0 起且包含兩端的區間，已在 Lean 中證明到標準矩陣的雙射性、秩保持性、共尾性及從 SRO 出發搜索的正確性。
使用了 ytosk 的 Val 與 googology-lean 的 bmsAllL 2。
未假設全域下降性或共尾性。單步展開保持性和可交換性有[反例](../README-zh-Hant.md)。

下表匯總 [RidgeCut.lean](RidgeCut.lean) 中可用的主要定理。

| 定理 | 內容 |
|---|---|
| Ridge.run_iff | 通過標準性、與上端點的字典序比較及 Val 刻畫逆映射返回矩陣的條件 |
| Ridge.rank_val | 轉換結果的 bmsAllL 2 的秩等於轉換前的 Term.val |
| Ridge.run_iff_rank | 只要項與矩陣中至少一個在區間內，就能以秩相等判定 |
| Ridge.search_iff | 對區間內的項，帶步數預算的搜索成功等價於得到區間逆映射的相應結果 |
| Ridge.run_stairs | V(W_(n+2)) 還原為 P 後接從 (110) 開始長度為 n+2 的階梯的矩陣 |
| Ridge.run_child | V(對 0 作用 psi_(k+2) 共 n+1 次所得的項) 還原為長度 k+3 的階梯的第 n+1 次展開 |

## 跟蹤規範化的理由

例如在 P (110)(220)(330) 內部，不能直接使用 psi_1(psi_2(W_3))。
ytosk 的 sf 將它變為 psi_1(W_3)。即使只以階梯長度為參數算出了值，
仍不知道在其下任意分支中這一處理是否正確。

[NormalFrame.lean](NormalFrame.lean) 的 Run 在每個節點保存兩個值。
x 是規範化後的子列貢獻依次相加所得的和，b 是用父列下標 a 計算 spArg a 0 x 的結果。
根據 Run.read 和 [RecordSum.lean](RecordSum.lean)，即使在更大的矩陣中
讀取同一子樹，子列的貢獻也分別與 x 的各項相同。Frame 保存追加最右子列前後的順序與規範形條件。
在 [NormalFocus.lean](NormalFocus.lean) 中，利用標準矩陣的父列條件，對最右節點發生的展開進行分類。

## 證明流程

1. 當末列具有正有限下標時，回溯到行 1 的父列。
   在 [NormalBranch.lean](NormalBranch.lean) 的 Branch.drop 中，將刪除最後一列後得到的值與基本序列的首項比較。
   在 [NormalCopies.lean](NormalCopies.lean) 中，以此為起點，邊平移邊複製同一分支。
   [NormalSpan.lean](NormalSpan.lean) 表明複製起點與 BM4 的父列一致。
2. 規範化消去中間節點時，基本序列的下標可能偏移一位。
   在 [NormalDiagonal.lean](NormalDiagonal.lean) 和 [NormalActive.lean](NormalActive.lean) 中跟蹤這一偏移，
   並在 [NormalRoot.lean](NormalRoot.lean) 中證明 n+2 個副本的值小於原值且不小於基本序列的第 n 項。
3. 從矩陣開頭複製時，將上一次展開得到的可數矩陣用於下一個副本。
   [NormalZero.lean](NormalZero.lean) 和 [NormalCap.lean](NormalCap.lean) 處理這一情形。
4. 若末尾是可數子樹，且為極限情形，則在 [NormalLimit.lean](NormalLimit.lean) 中用子樹的基本序列逼近。
   若為後繼情形，則在 [NormalRepeat.lean](NormalRepeat.lean) 中連同父列一起複製。
   [NormalSequence.lean](NormalSequence.lean) 從這些共尾序列得出對全部展開結果的結論。
5. [NormalResolve.lean](NormalResolve.lean) 的 resolve 對 BM4 的展開關係使用良基歸納法。
   對於原子矩陣，exhaust 表明這種表示涵蓋所有較小的標準矩陣。
   [NormalRidge.lean](NormalRidge.lean) 的 Ridge.tree 和 Ridge.range 使用任意長度的階梯處理上端點及其下方的區間。

## 與全域結論的差距

[RidgeGaps.lean](RidgeGaps.lean) 的 complete_above_ridge 將全域命題歸結為以下兩項證明。
這裡 P 為滿足 Gaps.High 的一般前綴。

- P (110)(221) 之後還有列的情形。
- 緊接 [pack](Branches-zh-Hant.md) 的是 (111)、(200)、(210) 之一的情形。

這並不意味著已在這些分支上證明瞭所有標準矩陣的秩保持性。
