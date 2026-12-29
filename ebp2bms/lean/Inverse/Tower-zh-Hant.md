[← Back](../README.md) | [Chinese (Simplified)](Tower-zh-Hans.md) | [Chinese (Traditional)](Tower-zh-Hant.md) | [English](Tower.md) | [Japanese](Tower-ja.md) | [Korean](Tower-ko.md)

# 直至 psi_0(W_w + W_1) 的逆映射

[Lean 證明](Tower.lean) | [秩相等的理由](../../../rank.md) | [上一區間](Lift-zh-Hant.md)

記上端點為 `L = psi_0(W_w + W_1)`，對應矩陣為 `P = (000)(111)(110)`。
`Tower.segment.convert` 是不超過 L 的可數標準項與字典序不超過 P 的標準三行矩陣之間的雙射。
此區間的共尾性和秩保持性已在無額外假設的條件下證明。求值關係使用 [Ytosk.Val](../../../Ytosk/lean/Ytosk/Val.lean)。

## 轉換規則

令 `F(x) = psi_0(W_w + x)`。
當 `x < L` 時，可從 x 的轉換結果直接構造 F(x) 的矩陣。

1. 將每列 `(a,b,c)` 改為 `(a+1,b,c)`。
2. 在最左側加上 `(000)(111)`。

例如，`F(0)` 變為 `(000)(111)`，`F(F(0))` 變為 `(000)(111)(100)(211)`。
當參數為 `W_1` 時，特別返回 P。當參數為 L 本身時，`F(L)` 不是標準項，結果為 `none`。

```lean
import Inverse.Tower
open Ytosk.Inverse.Tower Googology.Notation.ExBuchholz

#eval run? (wrapTerm (wrapTerm .nil))
-- some [(0, 0, 0), (1, 1, 1), (1, 0, 0), (2, 1, 1)]
#eval run? (wrapTerm Term.tW)
-- some [(0, 0, 0), (1, 1, 1), (1, 1, 0)]
```

`run?` 遞歸應用這一規則，對剩餘項使用區間的一般搜索。
在 `run_spec` 中對所有輸入證明瞭與一般搜索的一致性。也處理和，對非標準項或區間外的項返回 `none`。
根據 `extends_lift`，在上一區間轉換成功的結果也保持不變。

## 同一上端點處的基本序列有何區別

`F^k(x)` 表示將 F 作用於 x 共 k 次所得的項。下標 n 從 0 開始。

| 系統 | 從上端點開始的第 n 次展開 |
|---|---|
| ytosk 的 ψ 基本序列 | `F^(n+1)(0)` |
| googology-lean 的 ψ 基本序列 | `F^(n+1)(1)` |
| googology-lean 的 BMS | 在 BM4 中以複製次數 n+1 展開 P 所得的矩陣 |

`peak_fs` 與 `exb_step` 給出兩個基本序列。根據 `interleave`，對每個 n 有

```text
F^(n+1)(0) < F^(n+1)(1) < F^(n+2)(0)
```

將 googology-lean 的 ψ 項和 BMS 按同一下標展開一次比較，結果如下。

| n | 用 BMS 展開 P | 用 ψ 基本序列展開 L 後再轉換 |
|---|---|---|
| 0 | (000)(111) | (000)(111)(100) |
| 1 | (000)(111)(100)(211) | (000)(111)(100)(211)(200) |
| 2 | (000)(111)(100)(211)(200)(311) | (000)(111)(100)(211)(200)(311)(300) |

**右側矩陣的末尾恰好多一列 `(n+1,0,0)`**（`converted_step`）。
左側矩陣的列數總為偶數，右側則為奇數，因此重新選取下標也不會一致（`no_matching_index`）。
再將右側矩陣按下標 0 展開一次，最後一列消失，即得到左側矩陣（`delete_last`）。
這是不滿足單步展開保持性卻滿足共尾性的具體例子。

## 證明要點與剩餘範圍

`upgrade` 與 `inner` 表明，即使按上述規則嵌入三行參數，其內部引用的列及對應的值也保持對應。
`pack_tree` 將此對應推廣到全部展開結果。末列為零列時，使用整個矩陣的有限次重復，
其他情形則使用參數的展開。`child` 處理 P 的各展開結果，`segment` 將範圍擴至含上端點。

在 `goals` 和 `goalsAll` 中，單步展開保持性與可交換性有反例。以全部三行矩陣為陪域的 `goalsAll` 還有滿射性的反例。

小於 SRO 的全域上保持秩的逆映射成為雙射所余的充要條件見 `rank_inverse_iff_above`。
對字典序大於 P 且末列非零的小於 SRO 的標準矩陣 M，尚未證明其值 v(M) 是標準項，
且對任意自然數 k 存在滿足下式的複製次數 n。

```text
n >= k + 2
v(M)[k] <= v(expand M n) < v(M)
```

這裡 `v(M)[k]` 表示 ytosk 基本序列的第 k 項。
