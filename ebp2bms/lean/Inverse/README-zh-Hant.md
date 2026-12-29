[← Back](../README.md) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# Ytosk 逆映射已證明共尾性的範圍

[全域問題](../README-zh-Hant.md) | [區間證明](Cofinal.lean) | [運行示例](Examples.lean) | [上端點的倍數](Multiples.lean) | [剩餘條件](Remaining.lean)

記 `H = psi_0(W_w)`。`W_w` 表示下標為 `w` 的大寫歐米伽。
對滿足 `0 <= a <= H` 的所有可數標準項，無需指定搜索上限即可計算 `Interval.convert`。
不假設 `Desc3` 和 `EvalCof`。直接使用求值關係 [Ytosk.Val](../../../Ytosk/lean/Ytosk/Val.lean)。

`Interval.image` 的像是第三行全為零的標準矩陣與上端點 `(0,0,0)(1,1,1)` 組成的集合。
包含空矩陣。對標準矩陣，只需檢查第二列的第三個分量是否為零，即可判定是否屬於兩行範圍。
列數不足時按零處理（`std2_test`）。

| 性質 | 從該區間到上述像的映射 |
|---|---|
| 定義 | 可計算。與求值關係的等價性見 `spec` |
| 單步展開的保持性 | 有反例 |
| 與展開的可交換性 | 有反例 |
| 單射性 | `injective` |
| 滿射性 | `onto` |
| 共尾性 | `cofinal`、`full_cofinal` |
| 秩保持性 | `rank`、`full_rank`、`rank_val` |

`Interval.goals` 和 `Interval.goalsAll` 是 googology-lean 的 `TransGoals`。
後者的陪域為 `bmsAllL 2` 中所有矩陣，故滿射性有反例。

## 計算

```lean
import Inverse.Cofinal
open Ytosk.Inverse.Interval Googology.Notation.ExBuchholz

#eval run? Term.tw
-- some [(0, 0, 0), (1, 0, 0)]
#eval run? (.cons .nil Term.tW Term.tw)
-- some [(0, 0, 0), (1, 1, 0), (0, 0, 0), (1, 0, 0)]
```

`run?` 判定項是否標準以及是否在範圍內，若超出範圍或不是標準項，則返回 `none`。
`run_iff` 給出輸出的充要條件。
舊版 Lean 的 `search` 在此區間內也能在充分大的有限預算下返回相同答案（`search_iff`）。
Python 版使用前綴的搜索的終止性仍是另一個問題。

## 共尾性的兩個方向

- `eval_cof` 表明，對小於矩陣的值的任意標準項 `t`，都存在一次展開使值不小於 `t`。從而可以在逆映射的每一步選取複製次數。
- `cofinal` 表明，對轉換後的矩陣展開一次所得到的結果，也可以先將原項展開一次再轉換，然後對矩陣展開有限次到達。允許零次。

證明利用了以下性質，即不同複製次數所得到的長度若不同，則展開結果的值也不同。
因此，用自然數為這些值編號時，編號沒有上界（`large_index`）。
另一方面，`H[0] = w` 在矩陣側至少需要兩步。
若 `k >= 1`，則 `H[k]` 對應於上端點以複製次數 `k+1` 展開所得的矩陣（`high_match`）。

## 三行全域的剩餘問題

`P = (0,0,0)(1,1,1)(1,0,0)` 的值為 `psi_0(W_w + 1)`。
複製次數為 `n` 時展開的值為 `H * n`，與 Ytosk 的基本序列的第 `n` 項相同（`Multiples.exact_fs`）。

根據 `Remaining.full_inverse_iff`，若要證明在小於 SRO 的全域上保持秩的逆映射的雙射性，
以下條件 `Bounds` 是充要條件。**此條件的一般證明尚未完成**。

對象為小於 SRO、長度至少為 3、第二列為 `(1,1,1)` 且末列非零的標準矩陣，但不包括 `P`。
只需每個矩陣 `M` 的值 `v(M)` 都是標準項，且對所有自然數 `k` 都存在滿足下式的複製次數 `n`。
這裡 `v(M)[k]` 表示 Ytosk 的基本序列。

```text
n >= k + 2
v(M)[k] <= v(expand M n) < v(M)
```

增加複製次數時，原展開成為新展開的前綴。
由這一關係和 BM4 的良基歸納法可推出所有複製次數下的下降性。
