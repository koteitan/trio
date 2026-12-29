[← Back](../README.md) | [Chinese (Simplified)](Grove-zh-Hans.md) | [Chinese (Traditional)](Grove-zh-Hant.md) | [English](Grove.md) | [Japanese](Grove-ja.md) | [Korean](Grove-ko.md)

# 直至 000 111 210 200 111 210 的逆映射與秩保持性

[全域中剩餘的輸入項](Width-zh-Hant.md) | [在 A(w+1) 以下再走一步](OmegaBundle-zh-Hant.md) | [上一區間](Weak-zh-Hant.md) | [區間定理](GroveCap.lean) | [拆分項再轉換的函數](GroveConvert.lean) | [全域的課題](Forest.lean)

三位數字表示矩陣的一列。令 w 為 omega，W_i 為 psi_i(0)，U(x) 為 psi_w(x)。

    F = 000 111 210 200
    t = U(W_w + 1)
    D = F 111 210
    c = psi_0(t + U(W_1))

根據 [Diagonal.run_iff](GroveCap.lean)，區間逆映射按照 ytosk 的 Val 將不超過 D 的標準矩陣與從 0 到 c 的標準項對應起來。包括兩端。
同一文件中的 rank_val 證明瞭輸出矩陣在 bmsAllL 2 中的秩與輸入項的 Term.val 一致。
locate_iff_rank 表明，若輸入項不超過 c 或候選矩陣不超過 D，則前綴搜索返回該矩陣等價於秩相等。

## 拆分輸入後轉換

當輸入具有以下形式時，可分別轉換各 x_i。

    psi_0(t + U(x_1) + ... + U(x_k))

設各 x_i 均小於 W_1。根據 [valid_iff](GroveConvert.lean)，上述項為標準形的充要條件為以下兩條。

1. 所有 x_i 都為標準項，且 x_i < c。
2. x_1 >= ... >= x_k。允許相同的值連續出現。

[convert?](GroveConvert.lean) 檢查這些條件。若滿足，從 F 開始，對於每個 x_i 放置一列 111，再將 x_i 的原像的所有列的第一個分量加 2 後接在後面。

```lean
import Inverse.GroveConvert
open Ytosk Ytosk.T Ytosk.Inverse.Grove.Diagonal

#eval convert? [one,z]
-- some [(0,0,0),(1,1,1),(2,1,0),(2,0,0),(1,1,1),(2,0,0),(1,1,1)]
#eval convert? [z,one]
-- none
```

convert_spec 給出與區間逆映射的一致性，convert_rank 給出秩保持性，Valid.search 給出與前綴搜索的一致性。
在[構造的證明](GroveAssembly.lean)中，利用較小矩陣可複製任意多次，證明整個輸出是標準矩陣。

## 上端點處的展開

M[n] 表示 BM4 中複製次數為 n 的展開。

| M | 值 |
|---|---|
| F | psi_0(t) |
| F 110 221 320 300 220 | psi_0(t + W_2) |
| F 111 | psi_0(t + W_w) |
| F 後接 n 個 111 | psi_0(t + W_w * n) |
| F 111 200 | psi_0(t + U(1)) |
| D | c |

- [GroveTower](GroveTower.lean) 處理 220 的展開中只有深度增加的四列副本。令 b(0) = 0、b(n+1) = psi_1(t + b(n))，則第 n 次展開的值為 psi_0(t + b(n))。[GroveCut](GroveCut.lean) 的 line_run 通過前綴搜索得到該矩陣。
- [GroveHigh](GroveHigh.lean) 中 111 的展開使深度和下標都增加。第 n+2 次展開的值為 psi_0(t + psi_(n+1)(t))。第 0 次展開為空矩陣，第 1 次展開為 F。
- 根據 [GroveMarkers](GroveMarkers.lean) 的 expansion 和 fs_eq，F 111 200 的第 n 次展開為 F 後接 n 個 111，值等於基本序列的第 n 項。
- [GroveCap](GroveCap.lean) 的 iter_tree 表明 D[n+1] 的值為 a(n)。這裡 a(0) = psi_0(t + W_w)，a(n+1) = psi_0(t + U(a(n)))。iter_run 表明 a(n) 的原像是 D[n+1]。

## 全域的剩餘條件

[GroveStandard](GroveStandard.lean) 的 Peak.rule 不把開頭固定為 F，而是處理在滿足條件的開頭部分之後追加 110 221 320 300 220 的情形。
根據 [Diagonal.complete_above](GroveCap.lean)，全域目標 Forest.Complete 等價於以下命題。

    對所有標準矩陣 B，若已對小於 B 的矩陣給出證明，
    且 Weak.Blocks.Pending Peak.rule B 並且 rank D < rank B，
    則 evaluate B 是標準項，且 rank B = BMRank.value (evaluate B) 成立。

這一最後的一般命題尚未證明。
