[← Back](../README.md) | [Chinese (Simplified)](Branches-zh-Hans.md) | [Chinese (Traditional)](Branches-zh-Hant.md) | [English](Branches.md) | [Japanese](Branches-ja.md) | [Korean](Branches-ko.md)

# 在 (110) 與 (211) 下嵌入矩陣

[秩的定義](Rank-zh-Hant.md) | [冪與對數](Epsilon-zh-Hant.md) | [Lean 計算實例](BranchExamples.lean)

## 已無條件證明逆映射與秩保持性的區間

[LowCut.lean](LowCut.lean) 的 `Low.segment.run?` 實現以下區間之間的雙向轉換。

| 一側 | 範圍 |
|---|---|
| 擴展 Buchholz | 從 0 到 psi_0(W_w + psi_1(W_1)) 的可數標準項，含端點 |
| 三行 BMS | 從空矩陣到 (000)(111)(110)(210) 的標準矩陣 |

w 是最小的無窮序數，W_a 為 psi_a(0)。矩陣採用從左向右的字典序。
求值使用 ytosk 的 `Val`，秩使用 googology-lean 的 `Rewrite.rank (bmsAllL_wf 2)`。

- 由 `Low.run_iff`，逆映射返回 M 等價於 M 屬於該區間且求值為原項。
- `Low.rank_val` 和 `Low.run_iff_rank` 用秩表示同一對應。
- `Low.goals` 包含該區間的單射性、滿射性、共尾性與秩保持性。單步展開保持性和可交換性仍有原來的反例。
- [LowSearch.lean](LowSearch.lean) 的 `Low.agrees` 表明，從 SRO 開始的 Lean 搜索在預算充分時也得到相同答案。`Low.checked` 檢驗了到達上端點的 10 次展開。

以上各項均不假設整個定義域上的下降性或共尾性。舊區間的上端點 psi_0(W_w + psi_1(w)) 位於該區間內部。

## 利用 (110) 的構造

將 M 的每列第一個分量加 d 的操作記為 shift(d,M)。設 P 為只有一個根的矩陣，其值為 psi_0(b)。

```text
put(P,M) = P ++ (110) ++ shift(2,M)
V(b,x)   = psi_0(b + psi_1(x))
U(P)     = P ++ (110)(210)
```

在 [Low.lean](Low.lean) 中證明瞭 (110) 的子列恰好是 M 的各個根，順序也一致，且其值之和等於 M 的值 x。
P 中除根之外的列沒有新的子列，下標也不會被後來追加的列改變。
因此，當和為標準形且 x 充分小時，put(P,M) 的值為 V(b,x)。

在 [LowStep.lean](LowStep.lean) 和 [LowTree.lean](LowTree.lean) 中分空矩陣、後繼、極限三種情形，對所有展開結果使用歸納法。

- 若 M 為空，則在 P 後緊接 (110)。其秩為超過 P 的秩的最小 ε 數。
- 若 M 以 (000) 結尾，令 N 為刪去末列所得的矩陣。展開時將 (110) 和 shift(2,N) 一起複製。
- 其他情況下，M 的展開與 put 可交換。M 的展開的共尾性傳遞給 V(b,x)。

在 [LowLimit.lean](LowLimit.lean) 和 [LowCut.lean](LowCut.lean) 中計算了 U(P) 的值和展開。
關於 P 的條件為 `Graft.Seed P b` 和 `Low.Large P (Om one)`。也用到了 U(P) 是標準矩陣這一點。

```text
evaluate(U(P)) = psi_0(b + psi_1(W_1))
U(P)[0]        = []
U(P)[n+1]      = put(P,U(P)[n])
evaluate(U(P)[n+1]) = fs(evaluate(U(P)),n)
```

這種情形下下標相差 1。根據 `Low.attach`，對小於 U(P) 的任意標準矩陣 M，put(P,M) 都是標準矩陣，且滿足上述求值公式。
令 P = (000)(111)，計算實例如下。

| x | V(W_w,x) 的矩陣 |
|---|---|
| 0 | (000)(111)(110) |
| w | (000)(111)(110)(200)(300) |
| eps(0) | (000)(111)(110)(200)(310) |
| psi_0(W_w) | (000)(111)(110)(200)(311) |

## 利用 (211) 的構造

```text
A(k)    = SRO[k+1]
stem(k) = SRO[k] ++ (111)
piece(M) = (211) ++ shift(3,M)
pack(k,[M1,...,Mr]) = stem(k) ++ piece(M1) ++ ... ++ piece(Mr)
F(k,x) = psi_0(W_(...W_x...))    使用 W 共 k+1 次
```

[Construction.lean](Construction.lean) 的 `chain_iff` 給出了 pack 成為小於 A(k) 的標準矩陣的條件。
等價條件是每個 M 都標準，存在 n 使它們都不超過 A(k)[n]，且按從大到小的順序排列。允許相同矩陣連續出現。其證明僅用了矩陣的展開關係。

在 [Groups.lean](Groups.lean) 和 [Terminal.lean](Terminal.lean) 的求值公式中，用到各 M 及其展開結果的求值均已證明且值 x 小於 A(k) 的值。

```text
t = 1 + w^x1 + ... + w^xr
evaluate(pack(k,[M1,...,Mr])) = F(k,w^t)
```

在 `Groups.all_correct` 中，利用關於嚴格小於目標的所有矩陣的歸納假設，推出非空列表的這一求值結果與秩相等。
這一歸納法尚未在全域完成。

[Spiral.lean](Spiral.lean) 處理在末尾再追加一個空矩陣的情形。m > 0 時展開結果的值為 F(k,w^t * m)，等於基本序列的第 m 項。
[Stem.lean](Stem.lean) 處理空列表。當 k > 0 時，stem(k) 展開成正數 m 個副本的值為 F(k,m)。

## 全域證明中的剩餘情形

根據 [Gates.lean](Gates.lean) 中截至 `complete_of_late` 的整理，前綴 P 為 SRO[k] 或 pack(k,L)。
在 [Sibling.lean](Sibling.lean) 中證明瞭所需短擴展的標準性，在 [LowRange.lean](LowRange.lean) 中處理了大於 P 且不超過 U(P) 的區間。
剩餘情形中出現的列如下。Q 表示後續列。

- P ++ (110)(210) ++ Q 且 Q 非空
- P ++ (110)(220) ++ Q 或 P ++ (110)(221) ++ Q
- P 為 pack 且緊隨 P 的列為 (111)、(200)、(210) 之一

此列表給出必要條件，並未斷言任意拼接這些列即可得到標準形。
