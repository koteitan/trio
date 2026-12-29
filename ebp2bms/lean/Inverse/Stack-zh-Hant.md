[← Back](../README.md) | [Chinese (Simplified)](Stack-zh-Hans.md) | [Chinese (Traditional)](Stack-zh-Hant.md) | [English](Stack.md) | [Japanese](Stack-ja.md) | [Korean](Stack-ko.md)

# 直至 psi_0(W_w + w) 的逆映射

[證明與運行示例](Stack.lean) | [區間逆映射](Cut.lean) | [矩陣拼接](Blocks.lean) | [先前區間](README-zh-Hant.md)

`Ytosk.Inverse.Stack.segment.convert` 將不超過 `psi_0(W_w + w)` 的可數標準項
轉換為字典序不超過 `(000)(111)(100)(200)` 的標準矩陣。包括兩端。
`(100)` 是單列 `(1,0,0)` 的簡寫。求值使用 [Ytosk.Val](../../../Ytosk/lean/Ytosk/Val.lean)。
在此區間內既不假設 `Desc3`，也不假設 `EvalCof`。

## 使用方法

```lean
import Inverse.Stack
open Ytosk.Inverse.Stack Googology.Notation.ExBuchholz

#eval segment.run? (.psi .nil (.cons Term.tw .nil Term.tw))
-- some [(0, 0, 0), (1, 1, 1), (1, 0, 0), (2, 0, 0)]
```

`run_iff` 給出輸出為 `some M` 的充要條件。
矩陣是小於 SRO 且不超過上端點的標準矩陣，輸入項等於該矩陣的值。
對區間外或非標準的項返回 `none`。無需搜索上限。
根據 `extends_interval` 和 `extends_blocks`，先前區間內得到的結果保持不變。

## googology-lean 轉換映射的性質

| 性質 | 到對應的標準矩陣區間 (`goals`) | 到全體三行矩陣 (`goalsAll`) |
|---|---|---|
| 單步展開的保持性 | 有反例 | 有反例 |
| 與展開的可交換性 | 有反例 | 有反例 |
| 單射性 | 已證明 | 已證明 |
| 滿射性 | 已證明 | 有反例。SRO 沒有原像 |
| 共尾性 | 已證明 | 已證明 |
| 秩保持性 | 已證明 | 已證明 |

共尾性指的是，對轉換後的矩陣展開一次得到的結果，也可以先將原項展開一次再轉換，
從那裡對矩陣再展開有限次到達。允許零次。
`psi_0(W_w)[0] = w` 是單步展開保持性的反例。對應矩陣之間至少需要兩步。

## 直至上端點的證明

令 `L(k)` 為在 `(000)(111)` 後依次排列 k 列 `(100)` 所得的矩陣。
`v` 表示 Ytosk 的求值，`M[n]` 表示以複製次數 n 展開。

```text
S = (000)(111)(100)(200)
v(S) = psi_0(W_w + w)
S[n] = L(n)
v(L(k)) = psi_0(W_w + k)
v(L(k+1)[n]) = v(L(k)) * n
```

最後一式展開後排列 n 個 `L(k)`。若 n 為 0，則為空矩陣。
`Tree.join` 以零列為界拼接矩陣，並證明後續展開中的值下降及共尾性。
在關於 k 的歸納法中應用這一點得到 `line_tree`。
`Cut.convert` 在每一步選擇最先達到或超過目標值的展開。由於值嚴格下降，故終止。

## 小於 SRO 的全域上的剩餘條件

根據 `rank_inverse_iff_above`，在全域上保持秩的逆映射成為雙射的充要條件為
`Above`。對象為小於 SRO 的標準矩陣中，字典序大於 S 且末列不是零列的矩陣 M。
尚未證明其值為標準項，且對任意自然數 k 都存在滿足下式的 n。

```text
n >= k + 2
v(M)[k] <= v(M[n]) < v(M)
```

這裡 `v(M)[k]` 為項的基本序列的第 k 項。
