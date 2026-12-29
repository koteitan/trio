[← Back](../README.md) | [Chinese (Simplified)](Rank-zh-Hans.md) | [Chinese (Traditional)](Rank-zh-Hant.md) | [English](Rank.md) | [Japanese](Rank-ja.md) | [Korean](Rank-ko.md)

# 通過三行 BMS 的秩研究逆映射

[推導序型上界](Width-zh-Hant.md) | [秩保持性的基本證明](../../../rank.md) | [轉換程序](../../README-zh-Hant.md) | [Lean 運行示例](RankExamples.lean)

## 已知結果及其範圍

設 `w` 為最小的無窮序數，`W_a = psi_a(0)`。

| 對象 | 已用 Lean 證明的內容 |
|---|---|
| 小於 SRO 的所有標準矩陣 | 秩的唯一性、秩的範圍、分解為按根求和 |
| 不超過 `psi_0(W_w + psi_1(w))` 的所有可數標準項 | ytosk 求值的逆映射、共尾性、秩保持性以及從 SRO 開始的 Lean 搜索的終止性 |
| 所有可數標準項 | 在 [Criterion.lean](Criterion.lean) 的 `probe_iff` 中證明瞭某條件與全域命題等價。該條件本身的全域證明尚未完成 |

## 從較小的矩陣計算秩

[Rank.lean](Rank.lean) 的 `BMRank.rank` 為 BM4 展開關係的秩。
也允許複製次數為 0。與原 googology-lean 的三行 BMS 的秩的一致性
由 [Inverse.lean](../Inverse.lean) 的 `bm4_rank` 保證。

```text
B([]) = 0
B(M)  = sup_n (B(M[n]) + 1)    (M 非空時)
```

根是第一個分量為 0 的列。設 A 為單根矩陣，用所有同樣只有一個根且
字典序小於 A 的標準矩陣 D 定義下標 I。

```text
I(A) = sup { I(D) + 1 | D < A }
B(A) = w ^ I(A)
```

這就是 `index_eq` 和 `principal_bms`。例如，`(000)` 的下標為 0，秩為 1。
在 A 後追加 `(100)`，下標增加 1，秩變為右乘 w 的結果。
這是因為展開結果是排列 n 個 A 所得的矩陣。

若有多個根，將按根分隔的部分從左向右依次記為 A1, ..., Ar，則

```text
B(M) = w ^ I(A1) + ... + w ^ I(Ar)
I(A1) >= ... >= I(Ar)
```

成立。`cnf` 給出這一分解，反之，`assemble` 表明按這一順序排列即可得到標準形。
這裡的和為序數和，故保留順序。到此為止沒有使用關於 ytosk 求值的猜想。

## 僅憑秩即可確定對應對象的範圍

在 [Common.lean](Common.lean) 中，`H = height` 是 SRO 矩陣本身的 BMS 秩，
`L = ceiling` 是 googology-lean 的 `Ord.psi Lam 0`。

- 標準矩陣的秩恰好遍歷從 0 到 H（不含）的每個序數一次（`matrices`）。
- 可數標準項的值恰好遍歷從 0 到 L（不含）的每個序數一次（`terms`）。

因此若 `Term.val(a) < H`，則存在唯一與 a 同秩的矩陣。
`Common.atRank` 是選出這一矩陣的非計算性映射。
`Common.convert` 在定義域外返回空矩陣。秩保持定理要求滿足上述範圍條件。
`Common.goals` 的滿射性反例針對陪域取為包含非標準形在內的全體三行矩陣的情形。

將對所有同秩的配對按 ytosk 的方法對矩陣求值都得到原項這一條件
記為 `Agreement`。若滿足該條件則推出 `L <= H`（`lower`）。
事實上，SRO 的直接展開給出一列值已知且在 L 中共尾的項。
若 H 小於 L，則可選取這樣的一個項，其值不小於 H。
對應展開矩陣的秩小於 H，因此另一個具有該秩的項也成為同一矩陣的值。這與求值結果的唯一性矛盾。

全域命題 `Forest.Complete` 等價於 `Agreement` 和 `H <= L` 同時成立。
僅憑 H 與 L 相等，不能確定與指定的 ytosk 求值的一致性。

## 已證區間與搜索

[Powers.lean](Powers.lean) 使用在 `(110)` 後接 k 個 `(200)` 的序列。
若前綴為 `(000)(111)`，則對所有自然數 k 已證明如下對應。

```text
psi_0(W_w + psi_1(k))  <->  (000)(111)(110)(200)^k
psi_0(W_w + psi_1(w))  <->  (000)(111)(110)(200)(300)
```

右邊的冪表示序列重復。將第二行的矩陣以複製次數 k 展開就得到第一行的矩陣。
`Powers.segment.run?` 可在不超過上端點的範圍執行。對於區間內的輸入，同秩的標準矩陣
與運行結果一致（`run_iff_rank`）。單步保持性及通過更換展開編號實現可交換性都存在
從 `(000)(111)` 到 `(000)(100)` 的反例。

[Search.lean](Search.lean) 的 `checked` 在從 SRO 到該上端點的 14 步中，
檢驗每步複製次數更少的候選矩陣是否全部落在已證區間內。
根據 `agrees`，對不超過上端點的每個輸入，只要 Lean 的 `search` 的預算充分大，結果就穩定。
Python 版逐列檢查，因此與這裡形式化的 Lean 搜索步驟不同。

## 將剩餘條件分解為有限計算

[Criterion.lean](Criterion.lean) 的 `probe_iff` 表明以下命題等價於全域命題。

對超過上端點的可數標準項 a，假設在某一預算下 `search` 返回 M。
對任意自然數 j, n，都存在滿足以下三個條件的 i 和預算 l。

1. `i < l`，且對項的基本序列有 `a[j] <= a[i]`。
2. `search a[i] l` 返回矩陣 C。
3. 按字典序有 `M[n] <= C`。

固定 l 後可用 `probe a M j n l` 判定。l 的存在性是關於無窮多個輸入的命題。

此條件充分有兩個原因。

- 對任意項，其上都有搜索成功的項（`Search.marker`）。從那裡不斷選取不低於目標的更小成功項，由良基性必到達目標（`total`）。
- 矩陣的每個展開結果都不超過某個較小成功項的矩陣，故矩陣的秩不超過項的值（`upper`）。反之，若首次出現秩過小的輸出，該秩的矩陣已被較小的項佔用。這與求值唯一性矛盾（`lower`）。

另一充分條件匯總於 [Limit.lean](Limit.lean) 的 `complete_of_indices`。
此時只需處理只有一個根、超過 `Series.summit`、中間也沒有 `(100)` 且末列也不是 `(110)` 的情形。
這一歸納法還同時證明根的參數的標準性。

## SRO 正下方的共尾性

在 [Markers.lean](Markers.lean) 中，對直接展開 SRO 得到的每個矩陣，已對所有複製次數證明求值公式。
令 `A[k] = SRO[k+1]`，`W^r(x)` 表示將 `x -> W_x` 重復 r 次的操作。
這裡 `A[k]` 的方括號表示矩陣編號，`A[k][n]` 的第二對方括號表示展開。

```text
F(k,x) = psi_0(W^(k+1)(x))
t(k,0) = w^2
t(k,n+1) = F(k,t(k,n))

evaluate(A[k])    = psi_0(W^(k+2)(1))
evaluate(A[k][0]) = 0
evaluate(A[k][n]) = t(k,n)                  (n >= 1)
```

`t(k,0)` 是遞推式的初值。複製次數為 0 的矩陣為空。
`Markers.direct_step` 表明任何展開結果的值都嚴格減小。
`cofinal_step` 表明，對小於原值的任意標準項，用任意大的複製次數都可找到超過該項的展開結果。
根據 `all_hits`，複製次數為正時，Lean 搜索可從該項恢復原展開結果。
因而 `Criterion.Test` 對每個 `A[k]` 成立（`all_pass`）。
僅憑此結果無法推出小於 `A[k]` 的所有矩陣的秩保持性。

## 分別考察兩個方向

在 [Directions.lean](Directions.lean) 中，`Hit(a,A)` 表示存在某個有限預算使 Lean 的 `search`
從 a 返回 A。下列兩項可選取不同的項作為見證。

- **輸出側**。若 `Hit(a,A)` 成功且 A 非空，則對任意展開結果 `A[n]`，
  存在滿足 `c < a` 且 `A[n] <= C` 的 `Hit(c,C)`。這等價於 `Desc3`（`outputs_iff`）。
- **輸入側**。若 `Hit(a,A)` 成功，則對任意 `b < a`，
  存在滿足 `b <= c < a` 的 `Hit(c,C)`。這等價於所有輸入均有有限預算（`inputs_iff`）。
  在 `Desc3` 下還等價於 `EvalCof`（`cof_iff`）。

僅假設輸出側，則所有標準矩陣都是某個成功項的輸出，且可推出 `B(A) <= Term.val(a)`。
若能證明兩個條件，則可推出全域的秩保持性（`independent`）。
兩者均已在不超過 `psi_0(W_w + psi_1(w))` 的範圍以及 SRO 正下方的 `A[k]` 處證明。
對其餘成功實例還需要統一證明（`output_iff` 和 `input_iff`）。
