[← Back](../README.md) | [Chinese (Simplified)](Crown-zh-Hans.md) | [Chinese (Traditional)](Crown-zh-Hant.md) | [English](Crown.md) | [Japanese](Crown-ja.md) | [Korean](Crown-ko.md)

# 直至 Q 210 321 310 420 530 的秩保持性

[上一區間](Spire-zh-Hant.md) | [秩與逆轉換](CrownCut.lean) | [整體劃分](OmegaPartition-zh-Hant.md)

三位數字表示一列。沿用上次的簡寫。

    Q = 000 111 210 210 110 221 320 300 411 510 510
    w = omega
    W_i = psi_i(0)
    U(x) = psi_w(x)
    A = U(W_w + W_1)
    C = psi_0(A)
    B = U(W_w + C)
    V(x) = psi_0(A + psi_1(B + x))

| 上端點 | 求值結果 |
|---|---|
| Q 210 320 430 （上次） | V(psi_1(W_3)) |
| Q 210 321 | V(psi_1(W_w)) |
| Q 210 321 310 420 530 | V(psi_1(W_w + psi_1(W_3))) |

已證明不超過最後一行的**全部標準矩陣**的秩保持性。在 Lean 中導入 `Inverse.CrownCut`，使用 `Ytosk.Inverse.Crown.Bound` 中的定理。

- `rank_all` 給出矩陣的秩與求值結果所表示的序數的一致性。
- `search_iff` 表明，對不超過上端點的值的可數標準項，從 SRO 出發的搜索與區間逆轉換返回相同矩陣。
- `locate_iff_rank` 聯繫前綴搜索的成功與秩相等。`onto` 和 `cofinal` 給出該區間的滿射性和共尾性。
- 由 `extends_segment`，上次逆轉換返回的矩陣保持不變。

## Q 210 321 的基本序列

令 G = Q 210 321。根據 [expand_limit](CrownGeneral.lean)，G[n] 是在 Q 後按 j 從 0 到 n-1 依次追加 (2+j,1+j,0) 所得的矩陣。

| n | G[n] | evaluate(G[n]) | evaluate(G)[n] |
|---|---|---|---|
| 0 | Q | V(0) | V(psi_1(1)) |
| 1 | Q 210 | V(W_1) | V(psi_1(W_1)) |
| 2 | Q 210 320 | V(psi_1(W_2)) | V(psi_1(W_2)) |
| 3 | Q 210 320 430 | V(psi_1(W_3)) | V(psi_1(W_3)) |
| 4 | Q 210 320 430 540 | V(psi_1(W_4)) | V(psi_1(W_4)) |

[exact_indices](CrownLimit.lean) 表明，兩邊相等的充要條件為 n >= 2。秩的證明使用第 n+2 個展開結果。即使去掉最初兩項，仍有展開結果可作為任意基本序列項的上界。

再令 H = G 310 420 530，則 H[n] 是在 G 310 後追加 n 個 (4+j,2,0) 所得的矩陣。此時根據 [Upper.step_eval](CrownUpper.lean)，從 n = 0 開始兩邊對所有 n 都相等。

## 可處理的標準化

上次把 Q 210 下出現的正有限下標的樹直接讀作項，並假設它是標準項。例如對 Q 210 320 430，需要單獨證明將 psi_1(psi_2(W_3)) 改為 psi_1(W_3)。

本次的 [forest_rank](CrownCut.lean) 可在 Q 210 M 是標準矩陣、`Normal.Body (Levels.idx 0) 3 M x` 成立且 V(psi_1(x)) 是標準項時使用。Body 記錄樹內部的標準化過程。[normalized](CrownGeneral.lean) 對標準化後的參數 x 使用良基歸納法處理這一過程。每一步將末尾分成六種情形，歸結為[複製與正下標的對角化](CrownActive.lean)、[下標 0 的對角化](CrownBranch.lean)、[可數極限的展開](CrownSolve.lean)等。這樣便可處理上表中任意長度的階梯。

對於 321 之後的部分，[Tail.fill](CrownTail.lean) 處理提升已證明的可數項的矩陣並接在後面的情形。[extend](CrownStage.lean) 利用該結論推廣到接上滿足深度 3 的 `Spire.Universal` 的森林的情形。

## 剩餘範圍

根據 [crown_partition](CrownCut.lean)，`First` 的剩餘部分是大於 H 直至 000 111 210 310 的範圍。要覆蓋小於 SRO 的全域，還需證明其後的區間。
