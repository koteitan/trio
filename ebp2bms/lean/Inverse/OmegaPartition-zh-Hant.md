[← Back](../README.md) | [Chinese (Simplified)](OmegaPartition-zh-Hans.md) | [Chinese (Traditional)](OmegaPartition-zh-Hant.md) | [English](OmegaPartition.md) | [Japanese](OmegaPartition-ja.md) | [Korean](OmegaPartition-ko.md)

# 直至下標 omega+1 的區間

[按下標轉換](Index-zh-Hant.md) | [直至下標 epsilon_0 的區間](Shield-zh-Hant.md) | [全域的剩餘命題](Width-zh-Hant.md)

令 w 為 omega，W_i = psi_i(0)，U(x) = psi_w(x)。U^m 表示迭代 m 次。
比較矩陣時使用標準矩陣的字典序。由第一個分量確定父子關係。

## 無條件得到的上界

記在 000 111 後依次排列 (2,1,0) 至 (m+1,1,0) 所得的矩陣為 B(m)。設 m >= 1。
在下表每行中，標準矩陣 M 小於左側上端點，等價於 M 自身及其所有展開結果的 ytosk 值都小於右側上端點。上端點矩陣本身的值等於右側的值。

| 矩陣上端點 | 項上端點 | 證明 |
|---|---|---|
| B(m) | P(m) = psi_0(U^m(W_1)) | [separates](OmegaSeparation.lean) |
| B(m) 111 | T(w,m) = psi_0(U^(m+1)(0)) | [inside_tag](OmegaIntervals.lean) |
| 000 111 210 320 | A(w+1) = psi_0(W_(w+1)) | [inside_wall](OmegaIntervals.lean) |

B(m) 是最後一行的矩陣以複製次數 m 展開的結果。其間還有 B(m) 111，滿足 P(m) < T(w,m) < P(m+1)。

### 列的條件

給每列 i 分配從 0 到 m 的標籤 f(i)。將存在滿足以下條件的分配方式記為 Fits m。

- 若第三個分量為 1，則要求 f(i) > 0。
- 若 f(i) = 1，則所有子列的第二個分量都必須為 0。
- 若 f(i) > 0 且子列 j 的第二個分量不小於父列的第二個分量，則要求父子列的第二個分量相等，子列第三個分量為 0，且 0 < f(j) < f(i)。

[fits_iff](OmegaLayers.lean) 表明 Fits m 等價於小於 B(m)。存在某個 m 使 Fits m 成立等價於小於 A(w+1) 的像。
[short_iff](OmegaShort.lean) 表明，在 Fits (m+1) 的條件上加上「標籤為 1 的列的第三個分量為 0 且無升級」，就等價於小於 B(m) 111。

在此範圍內，由 [subscript](OmegaIndices.lean)，若某列的第三個分量為 1 或有升級，則其 v 為 w，否則為第二個分量。從 v 為 w 的列走到 v 為 w 的子列時標籤必然減小。有限下標的標準化可能使項從參數內部移出。[Below.fold 和 upper_fold](OmegaBound.lean) 也涵蓋這種情形，給出了上界。

根據 [omega_column](OmegaFold.lean)，下標為 w 的列的值等於將子列的值從左到右依次用 sumN 相加再應用 U 的結果。進一步地，該列的值是標準項當且僅當和是標準項。
[subscripts_sorted](OmegaSiblings.lean) 表明，具有相同父列的各列的 v 從左至右非增。兩者均未假設秩保持性。

## 證明秩保持性尚需完成的工作

[partition](OmegaPartition.lean) 證明，在 A(w+1) 的像以下所有矩陣上完成證明等價於在以下各區間上證明 [Bridge](OmegaBridge.lean)。

| 區間 | 矩陣的上下端點 | 項的上下端點 |
|---|---|---|
| First | 從 [D](Grove-zh-Hant.md) 到 B(2) | 從 [c](Grove-zh-Hant.md) 到 P(2) |
| Left n | 從 B(n+2) 到 B(n+2) 111 | 從 P(n+2) 到 T(w,n+2) |
| Right n | 從 B(n+2) 111 到 B(n+3) | 從 T(w,n+2) 到 P(n+3) |

n 非負。Bridge 的內容如下。

> 設矩陣 M 為區間內不含兩端的標準矩陣，a 為區間內不含下端點、含上端點且滿足 [critical](Width-zh-Hant.md) 的可數標準項。若 a 的所有超過下端點的基本序列項都能表示為大於矩陣下端點且小於 M 的矩陣的值，則 a 也能表示為大於矩陣下端點且不超過 M 的矩陣的值。

此條件可在各區間內部檢驗，不使用序數。條件本身尚待證明。若對所有區間均成立，則由 [rank_at 和 tower_at](OmegaPartition.lean) 可推出原轉換在下標 w+1 處的秩保持性以及在所有 T(w,m) 處的秩保持性。

根據 [arch_partition](ArchCut.lean)，First 等價於把下端點提高至 [000 111 210 200 200](Arch-zh-Hant.md) 及其值 psi_0(U(W_w+2)) 後的 BeyondArch。
