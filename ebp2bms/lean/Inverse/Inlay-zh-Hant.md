[← Back](../README.md) | [Chinese (Simplified)](Inlay-zh-Hans.md) | [Chinese (Traditional)](Inlay-zh-Hant.md) | [English](Inlay.md) | [Japanese](Inlay-ja.md) | [Korean](Inlay-ko.md)

# 直至 000 111 210 210 110 221 320 300 411 510 510 210 310 400 的秩保持性

[上一區間](Arbor-zh-Hant.md) | [整個區間的定理](InlayCut.lean) | [剩餘區間的劃分](OmegaPartition-zh-Hant.md)

每列用三位數字表示，空格表示列的拼接。下表每行中，不超過左側矩陣的所有標準矩陣與不超過右側項的所有可數標準項相對應。

    w = omega
    W_i = psi_i(0)
    U(x) = psi_w(x)
    A = U(W_w + W_1)
    C = psi_0(A)
    B = U(W_w + C)
    P = 000 111 210 210
    Q = P 110 221 320 300 411 510 510

| 矩陣上端點 | 項上端點 |
|---|---|
| P | C |
| P 110 221 320（上次） | psi_0(A + psi_1(U(W_2))) |
| Q | psi_0(A + psi_1(B)) |
| Q 210 | psi_0(A + psi_1(B + W_1)) |
| Q 210 310 | psi_0(A + psi_1(B + psi_1(W_1))) |
| Q 210 310 400（本次） | psi_0(A + psi_1(B + psi_1(psi_1(1)))) |

## 上端點處的展開

記最後一行的矩陣為 R，對應項為 t。[expand_roof 和 eval_expand](InlayCut.lean) 對所有自然數 n 證明瞭下列兩式。

    R[n] = Q 210 (n 個 310)
    evaluate(R[n]) = t[n] = psi_0(A + psi_1(B + psi_1(W_1 * n)))

例如 R[0] 為 Q 210，R[1] 為 Q 210 310，R[2] 為 Q 210 310 310。
這種逐下標的一致性是在上端點 R 處證明的。在整個區間上則使用以下共尾性。

## 轉換的性質

導入 `Inverse.InlayCut`，使用 `Ytosk.Inverse.Inlay.Bound` 中的定理。
無需假設全域的下降性或共尾性。

| 定理 | 內容 |
|---|---|
| `rank_all`、`rank_val` | 每個矩陣的秩與其求值結果表示的序數相同。將逆轉換的輸出嵌入 googology-lean 的 `bmsAllL 2` 後仍保持輸入的秩 |
| `run_iff`、`extends_segment` | 用 ytosk 的 `Val` 刻畫區間內的逆轉換。在原區間上輸出不變 |
| `search_iff`、`agrees` | 從 SRO 出發的搜索在次數充分多時成功，之後仍返回同一矩陣 |
| `locate_iff_rank` | 若輸入項和候選矩陣至少一者位於區間內，前綴搜索返回該候選等價於秩相等 |
| `onto`、`cofinal` | 每個矩陣都有原像。對輸出矩陣的任一單步展開結果，都可選取輸入項的一次展開結果，從其轉換所得的矩陣經零次或多次展開到達前者 |

## 證明結構

1. [InlayStep](InlayStep.lean) 處理將 P 提升三層所得的 300 411 510 510。當參數小於 C 時可用上一區間的證明。C 本身通過其基本序列處理。
2. [InlayClose](InlayClose.lean) 的 `Front.close` 將已證明的矩陣提升兩層後追加在末尾。[InlayLimit](InlayLimit.lean) 的 `diagonal` 從反復追加所得的基本序列推出上端點的對應。
3. [InlayBranch](InlayBranch.lean) 的 `add_all` 在 210 之下將任意已證明的矩陣提升三層，追加在已可讀取的部分之後。若為後繼數，複製包含緊前矩陣的塊。若為極限數，用參數的基本序列項從上方覆蓋矩陣的展開結果。
4. [InlayRun](InlayRun.lean) 的 `extend` 表明，追加一個 310 後仍可用相同的構造。[InlayEnd](InlayEnd.lean) 的 `all_rows` 和 `end_closed` 處理任意多個 310 及其極限。

## 剩餘範圍

根據 [inlay_partition](InlayCut.lean)，[第一個區間 First](OmegaPartition-zh-Hant.md) 中剩下的是大於 R 直至 000 111 210 310 的部分。後者的值為 psi_0(U(U(W_1)))。更高區間及小於 SRO 的全域的秩保持性也尚未證明。
