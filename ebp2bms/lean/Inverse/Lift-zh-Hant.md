[← Back](../README.md) | [Chinese (Simplified)](Lift-zh-Hans.md) | [Chinese (Traditional)](Lift-zh-Hant.md) | [English](Lift.md) | [Japanese](Lift-ja.md) | [Korean](Lift-ko.md)

# 直至 psi_0(W_w + psi_0(W_w)) 的逆映射

[轉換與證明](Lift.lean) | [各區間共有的性質](Interface.lean) | [上一區間](Stack-zh-Hant.md)

令 `H = psi_0(W_w)`。`Ytosk.Inverse.Lift.segment.convert` 是
不超過 `psi_0(W_w + H)` 的可數標準項與字典序不超過 `(000)(111)(100)(211)` 的標準矩陣之間的雙射。
包括上端點和空矩陣。直接使用 [Ytosk.Val](../../../Ytosk/lean/Ytosk/Val.lean)。

## 轉換規則

在 `x <= H` 中，設項 x 對應的矩陣為 M。
`psi_0(W_w + x)` 對應的矩陣是將 M 第一行的每個分量加 1，再在開頭加兩列 `(000)(111)` 得到的（`run_wrap`）。

| x | M | psi_0(W_w + x) 對應的矩陣 |
|---|---|---|
| 0 | 空 | (000)(111) |
| w | (000)(100) | (000)(111)(100)(200) |
| psi_0(W_1) | (000)(110) | (000)(111)(100)(210) |
| H | (000)(111) | (000)(111)(100)(211) |

```lean
import Inverse.Lift
open Ytosk.Inverse.Lift Googology.Notation.ExBuchholz

#eval segment.run? (.psi .nil (.cons Term.tw .nil (.psi .nil Term.tW)))
-- some [(0, 0, 0), (1, 1, 1), (1, 0, 0), (2, 1, 0)]
```

`run?` 處理區間內所有標準項，包括和。若在區間外或不是標準形，則返回 `none`。
在 `extends_stack` 中證明瞭與上一區間的轉換結果一致。

## BMS 的秩

[googology-lean 的秩](https://github.com/koteitan/googology-lean/blob/main/Googology/Rank.lean)是由一步展開可達的各結果的秩決定的序數。
在[三行 BMS](https://github.com/koteitan/googology-lean/blob/main/Googology/Trans/BMS/common/AllL.lean) 中，空矩陣是停止狀態。

```text
rank([]) = 0
rank(M)  = sup { rank(M[n]) + 1 | n = 0, 1, 2, ... }   (M 非空時)
```

這裡 `M[n]` 是 `bmsAllL 2` 中下標為 n 的展開。ytosk 的 BM4 中複製次數為 n+1。
BM4 也允許複製次數為 0。兩者的秩一致已在 [bm4_rank](../Inverse.lean) 中證明。

- `Cut.rank_injective` 表明，對所有小於 SRO 的標準矩陣，秩相同則矩陣相同。
- `Lift.run_iff_rank` 表明，當可數標準項 a 與小於 SRO 的標準矩陣 M 中至少一個在本區間內時，以下等價式成立。

```text
segment.run? a = some M  <=>  rank(M) = Term.val(a)
```

兩者都在區間外時左邊恆假，故不主張此等價式。

## 共尾性與剩餘問題

`goals` 無額外假設地證明瞭單射性、滿射性、共尾性和秩保持性。
單步展開的保持性及與展開的可交換性有[與先前相同的反例](../README-zh-Hant.md)。
以所有三行矩陣為陪域的 `goalsAll` 還有滿射性的反例。

`rank_inverse_iff_above` 給出保持秩的逆映射在小於 SRO 的全域上成為雙射的充要條件。
對象是小於 SRO、在字典序上大於本次上端點且末列不是零列的標準矩陣 M。
尚未證明其求值結果 v(M) 是標準項，且對任意自然數 k 都存在滿足以下條件的複製次數 n。

```text
n >= k + 2
v(M)[k] <= v(expand M n) < v(M)
```
