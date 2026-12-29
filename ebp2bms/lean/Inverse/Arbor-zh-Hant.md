[← Back](../README.md) | [Chinese (Simplified)](Arbor-zh-Hans.md) | [Chinese (Traditional)](Arbor-zh-Hant.md) | [English](Arbor.md) | [Japanese](Arbor-ja.md) | [Korean](Arbor-ko.md)

# 直至 000 111 210 210 110 221 320 的秩保持性

[上一區間](Arch-zh-Hant.md) | [本次解決的條件](Canopy-zh-Hant.md) | [整個區間的定理](ArborFinal.lean) | [下一區間](OmegaPartition-zh-Hant.md)

[Canopy](Canopy-zh-Hant.md) 中最後剩餘的條件 `Tails` 已在 [ArborTop.lean](ArborTop.lean) 中證明。
因此，下表每一行都給出了不超過左側矩陣的**所有標準矩陣**與不超過右側項的**所有可數標準項**之間的對應。
令 w 為 omega，W_i = psi_i(0)，U(x) = psi_w(x)。

| 矩陣上端點 | 項上端點 | 證明 |
|---|---|---|
| 000 111 210 200 200 | psi_0(U(W_w + 2)) | [ArchCut](ArchCut.lean) |
| 000 111 210 210 | psi_0(U(W_w + W_1)) | [ArborCut](ArborCut.lean) |
| 000 111 210 210 110 221 320 | psi_0(U(W_w + W_1) + psi_1(U(W_2))) | [ArborFinal](ArborFinal.lean) |

## 轉換與秩

在 Lean 中導入 `Inverse.ArborFinal`，使用 `Ytosk.Inverse.Canopy.Larger`。
以下內容均在 [ArborFinal.lean](ArborFinal.lean) 中。不使用全域假設 `Desc3` 和 `EvalCof`。

| 名稱 | 內容 |
|---|---|
| `formula`、`run_top` | 上端點的項表達式及其轉換結果 |
| `segment_domain`、`run_iff` | 區間逆映射 `segment.run?` 的定義域及用 ytosk 的 `Val` 刻畫輸出 |
| `rank_all` | 每個矩陣的求值結果都是標準項，其序數等於矩陣本身的秩 |
| `rank_val` | 將轉換結果嵌入 googology-lean 的 `bmsAllL 2` 後的秩等於輸入的 `Term.val` |
| `succeeds`、`search_iff` | 從 SRO 開始的 `search` 在搜索次數充分多時成功，並與區間逆映射一致 |
| `locate_iff_rank` | 前綴搜索 `Locate.run` 返回候選矩陣等價於秩相等。只需輸入或候選至少一者在區間內 |
| `cofinal` | 對輸出矩陣的任一單步展開結果，可選擇輸入的一個單步展開結果，從其轉換結果經有限次展開到達矩陣側的展開結果。允許零次 |
| `onto` | 區間內每個標準矩陣在前綴搜索下都有原像 |

這裡沒有斷言相同編號的單步展開總是一致。在[最後一個參數變為 1 的例子](CanopyExact.lean)中，求值結果位於基本序列的兩個相鄰項之間。
對於上次的和的直接轉換 `Canopy.run?`，也已在 [direct_rank 和 direct_locate](ArborCut.lean) 中證明其保持秩並與前綴搜索一致。處理整個區間的入口為 `Canopy.Larger.segment.run?`。

## Tails 的證明

設每個 M_i 都是非空標準矩陣，已給出展開樹的證明和值 x_i。lift2 表示給所有列的第一個分量加 2。

    P = 000 (111 210 lift2(M_1)) ... (111 210 lift2(M_k))
    A = U(W_w + x_1) + ... + U(W_w + x_k)

設 psi_0(A) 是標準項，令 R = U(W_w)。當 n >= 0 時，以下兩行的差異至關重要。

| 矩陣 | ytosk 的值 |
|---|---|
| P (111 210)^(n+1) | psi_0(A + R*n + U(W_1)) |
| P (111 210)^(n+1) 111 | psi_0(A + R*(n+1)) |

末尾的 111 改變了緊鄰其前的 210 的貢獻。利用這一點，即使塊的內容消失，也能構造對應於基本序列的矩陣。
先前的 [Arch](Arch-zh-Hant.md) 處理了 M_i 都為 000 的情形。

1. 在 [ArborBase](ArborBase.lean) 和 [ArborPath](ArborPath.lean) 中，將前置部分推廣到任意塊序列，證明瞭複製和列求值的相關結論。
2. [ArborFocus](ArborFocus.lean) 的 `blocks_end` 根據最後一個 M_i 是後繼數還是極限數分類討論。後繼數且內容消失時使用上表第二行。極限數時使用 M_i 自身的基本序列。[ArborResolve](ArborResolve.lean) 將這些結論應用於內部展開。
3. 在 [ArborRows](ArborRows.lean) 和 [ArborDiagonal](ArborDiagonal.lean) 中，從直至 P 的證明構造了直至在 P 後拼接任意正數次 111 210 所得矩陣的證明。
4. [ArborTop](ArborTop.lean) 的 `complete` 沿矩陣的可達關係使用良基歸納法。由於 P 小於加上尾部的矩陣，上一項所需的 P 的證明來自歸納假設。由此推出 `Tails`。
5. [ArborNext](ArborNext.lean) 的 `large_solved` 處理在滿足條件的較大前置部分之後追加 110 221 320 的情形。將其應用於 000 111 210 210，推廣至最後一行。

## 剩餘區間

由 [arbor_partition](ArborFinal.lean)，將 [OmegaPartition](OmegaPartition-zh-Hant.md) 第一個區間中的剩餘部分縮小至以下範圍。

    大於 000 111 210 210 110 221 320
    不超過 000 111 210 310

該上端點的值為 psi_0(U(U(W_1)))。其上的區間也有待處理，小於 SRO 的全域上的秩保持性尚未證明。
