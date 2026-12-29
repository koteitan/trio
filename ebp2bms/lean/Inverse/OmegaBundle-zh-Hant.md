[← Back](../README.md) | [Chinese (Simplified)](OmegaBundle-zh-Hans.md) | [Chinese (Traditional)](OmegaBundle-zh-Hant.md) | [English](OmegaBundle.md) | [Japanese](OmegaBundle-ja.md) | [Korean](OmegaBundle-ko.md)

# 在 A(w+1) 以下沿基本序列再走一步

[原映射及至多兩步的轉換](Index-zh-Hant.md) | [已證區間](Grove-zh-Hant.md) | [轉換函數](OmegaBundleConvert.lean) | [原映射的秩的剩餘條件](OmegaBundleSup.lean)

設 w 為 omega，W = psi_w(0)，W_i = psi_i(0)，U(x) = psi_w(x)。
令 A(b) = psi_0(W_b)。T(b,n) 為 A(b+1) 的基本序列的第 n 項，
T(w,n) = psi_0(U^(n+1)(0))。U 的上標表示迭代次數。
方括號表示 googology-lean 從第 0 項開始的基本序列。

## 使用方法

```lean
import Inverse.OmegaBundleChecked
open Googology.Notation.ExBuchholz
open Ytosk.Inverse.Index.NextLayer.Deeper

#eval convert? (Input.term ⟨0,0,2⟩).1
-- some [(0,0,0),(1,1,1),(2,1,0),(2,1,0),(1,1,1)]
#eval convert? Term.tw
-- some [(0,0,0),(1,0,0)]
#eval convert? Term.tW
-- none
```

輸入為 Term。Input.term ⟨n,i,j⟩ 用來構造示例 T(w,n+2)[i][j]。
[decode](OmegaBundleDecode.lean) 從項還原 U 的迭代次數、下標及基本序列的編號。
用還原的數重建輸入，僅當它與原項相等時才採用。

根據 [accepted_iff](OmegaBundleConvert.lean)，可轉換的恰好是滿足以下任一條件的可數標準項。
記原轉換為 g，本次轉換為 h。

- 能用 g 轉換。
- 不超過 [Grove 的上端點 c](Grove-zh-Hant.md)。
- 是某個可用 g 轉換且不超過 A(w+1) 的項的基本序列項。

extends_old 表明 g 的全部輸出均得到保留。
[original_goal](OmegaBundleChecked.lean) 表明在正下標時與原來的 exbToTrio 一致。
對 A(0) 使用原有的修正。
Pair.val 給出與 ytosk 的 Val 的一致性，Pair.reach 給出一次或多次展開的可達性的保持與反映，
Pair.compare_rank 給出秩的大小關係的一致性。

## 共尾性成立的範圍

根據 [cofinal_iff](OmegaBundleChecked.lean) 和 [Pair.closed_iff](OmegaBundleCofinal.lean)，
對可用 h 轉換的項 a，以下三條等價。

1. a 屬於[至多一步的轉換 f](Index-zh-Hant.md) 的定義域，或不超過 c，或能用 g 轉換且不超過 A(w+1)。
2. a 的所有基本序列項都能用 h 轉換。
3. 對 h(a) 的每個展開結果 M，存在 a 的基本序列項 b，使得從 h(b) 經零次或多次展開可到達 M。

特別地，對 T(w,n+2)[i][j]，這一條件成立當且僅當 i = 0 時 j 為 0 或 1，i > 0 時 j = 0（fresh_iff）。
T(w,2)[0][2] 能用 h 轉換，但條件 3 不成立。[Pair.missing](OmegaBundleCofinal.lean) 還表明在該點存在不屬於 h 的像的展開結果。

## 如何處理第 0 個基本序列項

在 [GroveIndex](GroveIndex.lean) 中證明瞭 g 的輸出中沒有介於以下兩個矩陣之間的矩陣。
較小者是 T(w,1) 的像，較大者是 T(w,2)[0] 的像。

    000 111 210 111
    000 111 210 300

記在 000 111 之後從深度 2 到 n+1 依次排列 (d,1,0) 所得的矩陣為 B(n)。B(0) 為 000 111。
H(n) 是在 B(n) 後追加 (n+2,1,0) 和 (n+3,0,0) 所得的矩陣，是 T(w,n+2)[0] 的像。
D(n,k) 是 H(n) 的第 k 次展開，在 BM4 中使用複製次數 k+1。
令 I(n,k) = h(T(w,n+2)[0][k])。

| 矩陣 | B(n) 之後的列 | 作用 U 共 n+1 次再用 psi_0 包裹之前的參數 |
|---|---|---|
| D(n,k) | k+1 個 (n+2,1,0) | W*k + W_1 |
| I(n,k+1) | k+1 個 (n+2,1,0) 和 111 | W*(k+1) |

I(n,0) 為 T(w,n) 的像。
在 [OmegaBundleSteps](OmegaBundleSteps.lean) 中證明瞭兩側的展開公式，
在 [OmegaBundleSearch](OmegaBundleSearch.lean) 中證明瞭以下嚴格順序。

    I(n,k) < D(n,k) < I(n,k+1)

這裡 < 表示從右側矩陣經一次或多次展開可到達左側矩陣。
[Joined.closed](OmegaBundleClosed.lean) 結合這一結果和正編號的結果，證明對不超過 A(w+1) 的所有 g 的輸入，兩側的任意展開結果都能使前綴搜索成功。

## 秩一致性的剩餘條件

[OmegaBundleRank](OmegaBundleRank.lean) 的 rank_iff 表明，h 整個定義域上的秩保持性等價於以下兩組上的秩保持性。

- 對 b > w 的 T(b,n+1)[i] 的像。
- T(w,n+2)[i][j] 的像中，i = 0 時滿足 j >= 2，i > 0 時滿足 j >= 1 的部分。

[OmegaBundleSup](OmegaBundleSup.lean) 的 original_iff 給出了原 exbToTrio 在所有正下標處保持秩的另一個充要條件。
對每個 b，取以下項序列 u 及對應的矩陣序列 f。

| b | u(n) | f(n) |
|---|---|---|
| w | psi_0(U^(n+1)(W*2)) | B(n) 後接 2 個 (n+2,1,0) 和 111 |
| 大於 w 且小於 epsilon_0 | T(b,n+1)[0] | g(u(n)) |

記 u(n) 的秩為 P(n)，f(n) 的秩為 Q(n)，則充要條件是以下兩式對所有 b 均成立。

    對所有 i，存在 j 使得 Q(i) <= P(j)
    對所有 i，存在 j 使得 P(i) <= Q(j)

這是因為 A(b+1) 的秩為 sup_n (P(n)+1)，其像的秩為 sup_n (Q(n)+1)。
無需假設每個 n 都滿足 P(n) = Q(n)。對所有 b 證明這兩個不等式的問題尚未解決。
