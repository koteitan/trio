[← Back](../README.md) | [Chinese (Simplified)](Canopy-zh-Hans.md) | [Chinese (Traditional)](Canopy-zh-Hant.md) | [English](Canopy.md) | [Japanese](Canopy-ja.md) | [Korean](Canopy-ko.md)

# 將 ytosk 的逆映射推廣到和

[上一區間](Arch-zh-Hant.md) | [逆映射](CanopyOrder.lean) | [定義域與實例](CanopyChecked.lean) | [秩保持性的剩餘條件](CanopyReduction.lean)

記 w 為 omega，W_i = psi_i(0)，U(x) = psi_w(x)。
Lean 的入口是 `Ytosk.Inverse.Canopy.run?`。輸入為 googology-lean 的 `Term`，輸出為 `Option Mat`。

## 輸入與輸出

根據 [domain](CanopyChecked.lean)，可數標準項轉換成功當且僅當滿足以下條件之一。

- 在 [Arch](ArchCut.lean) 中已證明的不超過 C = psi_0(U(W_w + 2)) 的項。
- 具有以下形式的項，其中各 x_i 為標準項。

      psi_0(U(W_w + x_1) + ... + U(W_w + x_k))
      k >= 1,  C >= x_1 >= ... >= x_k > 0

對第二種形式，首先放置 000。用 Arch 轉換各 x_i，給各列的第一個分量加 2，拼接在 111 210 之後。
兩種方法都適用時，結果一致（[extends_old, extends_new](CanopyOrder.lean)）。

| x 的列表 | 輸出 |
|---|---|
| 2 | 000 111 210 200 200 |
| 3 | 000 111 210 200 200 200 |
| 2, 1 | 000 111 210 200 200 111 210 200 |
| w | 000 111 210 200 300 |

[run_sound](CanopyOrder.lean) 表明輸出是標準矩陣，按 ytosk 的 Val 求值可還原原項。
任意兩個轉換成功的項之間經正有限次展開可達，等價於轉換後經正有限次展開可達。
[reach](CanopyOrder.lean) 是關於 trio 的定理，[bms_reach](CanopyChecked.lean) 是關於 googology-lean 的 bmsAllL 2 的定理。

## 與相同編號的基本序列項不一致的例子

    P = 000 111 210 200 200
    A = P 111 210 200
    t = U(W_w + 2)
    R = U(W_w)
    a = psi_0(t + U(W_w + 1))

這裡 n 為矩陣的複製次數，ψ 的基本序列也從 0 開始編號。
當最後的 200 消失時，末尾剩下的 111 210 與內部的 111 210 的值不同。

| n | expand A n | ytosk 的求值結果 | a[n] |
|---|---|---|---|
| 0 | P | psi_0(t) | psi_0(t) |
| 1 | P 111 210 | psi_0(t + U(W_1)) | psi_0(t + R) |
| 2 | P 111 210 111 210 | psi_0(t + R + U(W_1)) | psi_0(t + R + R) |

根據 [branch_between](CanopyStep.lean)，在本例中對任意 n >= 1 有

    a[n-1] < evaluate (expand A n) < a[n]

[interleave](CanopySup.lean) 表明，對所有轉換成功的非空矩陣，兩側展開結果的值互相共尾。
這裡 bmsAllL 2 的第 i 項對應於複製次數 i+1。
由 [value_sup](CanopySup.lean)，輸入項的序數等於對這些矩陣求值得到的各序數分別加 1 後的上確界。

## 轉換基本序列項本身會怎樣

改變上例末尾的 1 時，不論前置部分多長，以下結論均成立。

- 末尾為 1 且複製次數 n >= 1 時，有上述嚴格不等式（[last_one](CanopyExact.lean)）。
- 末尾為 y+1 且 y > 0 時，對所有 n >= 0，轉換 a[n] 得到的矩陣與 expand A n 相同（[successor_commutes](CanopyExact.lean)）。
- 末尾大於 1 時，包括極限數在內，所有正編號的基本序列項和矩陣展開結果都屬於轉換所給出的對應（[images](CanopyBridge.lean)）。

最後一種情形中，將基本序列項 a[n] 的轉換結果記為 B(n)。
根據 [sandwich](CanopyBridge.lean)，對任意 k >= 0，存在 k < i < j 使得以下可達關係成立。每個箭頭都表示在 trio 中展開正有限次。

    B(j+1)  -->  expand A i  -->  B(k+1)

這裡比較的是矩陣本身的可達關係，未使用秩保持性假設。

## 秩保持性的剩餘問題

上述上確界使用的是按 ytosk 讀取展開所得矩陣的值。
對直至 C 的整個區間，已證明它與矩陣自身的秩相同，而對大於 C 的部分，尚無一般證明。

[rank_iff](CanopyReduction.lean) 表明，不超過 000 111 210 210 的所有標準矩陣的秩保持性等價於以下條件 Tails。

- 在大於 000 111 210 200 200 且小於 000 111 210 210 的標準矩陣中，考慮在 `trunk S` 後拼接 111 210 至少一次所得的矩陣。
- S 滿足 `Good S`。即每個塊的內容非空且有展開樹的證明，整體對應的項也是標準項。
- 對每個這種形式的矩陣，還需證明由它出發的整棵展開樹滿足 `Certified`。僅對末尾的 111 210 求值還不夠。

直至該上端點的整個區間與本次 `run?` 能處理的輸入集合不同。
