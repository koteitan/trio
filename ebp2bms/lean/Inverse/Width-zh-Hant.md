[← Back](../README.md) | [Chinese (Simplified)](Width-zh-Hans.md) | [Chinese (Traditional)](Width-zh-Hant.md) | [English](Width.md) | [Japanese](Width-ja.md) | [Korean](Width-ko.md)

# 秩的一致性與逆映射的全域性

[秩的基本性質](Rank-zh-Hant.md) | [原轉換的範圍](Shield-zh-Hant.md) | [上界的證明](WidthAgreement.lean) | [用基本序列判定](WidthClosure.lean)

由 [Common.complete_iff_agreement](WidthAgreement.lean)，以下兩條等價。

1. 每個可數標準項在 ytosk 求值下恰有一個原像，所有標準矩陣都在逆映射的像中，且秩保持不變。
2. 若標準矩陣 M 與可數標準項 a 的秩相同，則 M 的 ytosk 值為 a。

對象矩陣限於小於 SRO 的範圍。稱第 2 條為 Agreement。第 2 條本身尚未證明。此前在 [Common.complete_iff](Common.lean) 中單獨要求的序型上界可由第 2 條推出。

## 從哪裡得到上界

記矩陣側的序型為 H，項側為 L。若 H 大於 L，則存在秩恰為 L 的標準矩陣 M。M 的所有展開結果 M[n] 的秩都小於 L，故根據 Agreement，M[n] 的秩等於其求值結果表示的序數。

這裡使用 [Width.marker](WidthExpand.lean)。記 M 的長度為 m。

    W(x) = psi_x(0)
    k = m * (3 + 2*m) + 2 + 2*m
    evaluate(M[n]) < psi_0(W^(k+2)(1))

右側上標為迭代次數。此不等式不依賴複製次數 n，既不假設求值下降，也不假設標準性。由於右側是小於 L 的標準項，將各 M[n] 的秩加 1 後的上確界也小於 L。這與 M 的秩為 L 矛盾。反向的 L <= H 由 [Common.lower](Common.lean) 給出。

## 為甚麼與複製次數無關

[Width.depth](Width.lean) 是遞歸追蹤和中各項下標時的最大層數。參數內部單獨處理。標準化 sf 不增加這一層數。若所有列的下標 v 至多 k 層，則由 [deep](Width.lean)，包括求值結果的參數內部在內都至多 k+1 層。

- [WidthEdge](WidthEdge.lean) 將 v 的依賴目標分為父列、升級目標以及經銜接子列到達的孫列。只有讀取孫列時才需給上限加 1。
- [WidthPrefix](WidthPrefix.lean) 通過依賴次序的下降限制返回不複製的開頭部分的次數。
- [WidthGate](WidthGate.lean) 和 [WidthCopy](WidthCopy.lean) 處理平移各行值的複製。當新根的下標被祖先提升時，該祖先讀取的孫列的第二個分量小於祖先的對應分量。這防止了深度隨每次複製增加 1。
- [WidthHorizontal](WidthHorizontal.lean) 處理不平移的複製。只有升級時才會讀取下一個副本。在原矩陣中，複製源的最後一個子列不是銜接子列。因此從根所讀取的孫列無法以相同高度回到下一個根。

## 不使用序數的剩餘命題

記 w 為 omega，W_i 為 psi_i(0)，U(x) 為 psi_w(x)。

    t = U(W_w + 1)
    c = psi_0(t + U(W_1))
    d = psi_1(t + W_2)

[Width.critical](WidthShape.lean) 判定 a 是否為大於 c 的單項 psi_0(b)，且 b 的所有加法單元是否都嚴格大於 d。若有首次不一致，必發生在通過此判定的項處。這是因為在首次不一致之前，參數的所有加法單元均不小於 d 的單項共尾地存在。若候選的最後一個加法單元不超過 d，則在去掉該單元的結果與候選之間不存在這樣的單項。

根據 [Width.closure_iff](WidthClosure.lean)，以下命題等價於全域目標。

> 任取通過上述判定的可數標準項 a 和標準矩陣 M。若 a 的基本序列的每一項都可表示為某個字典序小於 M 的標準矩陣的值，則 a 也會作為某個不超過 M 的矩陣的值出現。

表示各基本序列項的矩陣可以分別選取，不限於 M 的直接展開結果。也無需假設原像的唯一性。
