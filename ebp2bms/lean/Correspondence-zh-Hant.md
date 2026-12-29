[← Back](../README.md) | [Chinese (Simplified)](Correspondence-zh-Hans.md) | [Chinese (Traditional)](Correspondence-zh-Hant.md) | [English](Correspondence.md) | [Japanese](Correspondence-ja.md) | [Korean](Correspondence-ko.md)

# ytosk 求值與標準三元數列在整個定義域上的對應

[Correspondence.lean](Inverse/Correspondence.lean) 匯集了雙向轉換及其證明。
[此前的說明](README-zh-Hant.md)中作為假設的 `Desc3` 和 `EvalCof`，分別
已在 `Correspondence.descent` 和 `Correspondence.evalCof` 中證明。

## 對應的對象

- 項取自 googology-lean 的 `Term.exbOT.State`，即小於 $`\Omega_1`$ 的所有標準項，包括 $`0`$。
- 矩陣取自 [trio.State](Inverse.lean#L146)，即滿足 ytosk 的 `Std` 且排除端點 `SRO` 的全體標準三行矩陣，包括空矩陣。

`toTrio a` 返回項 $`a`$ 對應的矩陣。這一對應由 ytosk 的求值關係 `Val` 確定。
反向的 `toPsi M` 對矩陣 $`M`$ 求值，將項的語法轉換為 googology-lean 的表示。

```lean
toTrio a = M ↔ Ytosk.Val M.1 (readTerm a.1)
```

這一等價關係即 `graph`，`equivalence` 給出了兩者間的雙射。
即使通過 `toAll` 嵌入所有三行矩陣的系統中，像也恰為上述標準矩陣。這就是 `image` 的內容。

## 在 Lean 中使用

按[構建方法](../README-zh-Hant.md#構建方法)放置依賴項，在倉庫根目錄執行以下命令。

```sh
cd ebp2bms/lean
lake build Inverse.Correspondence
```

```lean
import Inverse.Correspondence
open Ytosk.Inverse Ytosk.Inverse.Correspondence

#eval (toTrio (Witness.num 3)).1
#eval (toTrio Witness.low).1
#eval (toTrio Witness.high).1
#eval (toPsi Witness.highM).1 == Witness.high.1

#check equivalence
#check matrix_rank
#print axioms rank
#print axioms cofinal
```

前三個例子為 $`3,\omega,\psi_0(\Omega_\omega)`$，依次得到以下矩陣。最後的核對結果為 `true`。

```text
(000)(000)(000)
(000)(100)
(000)(111)
```

`toTrio` 從 1 開始依次增加 [search](Inverse.lean#L942) 的搜索上限。
在某個有限上限下必然成功，每次失敗都會使距離成功的最少剩餘次數減小。
這個量僅用於終止性證明。項很大時計算會耗時較長。
[Python 版](../inverse.py)是還使用了前綴的另一種實現，這裡的終止性證明針對 Lean 版。

## 已證明的性質

| 性質 | 從項到矩陣 | 從矩陣到項 |
|---|---|---|
| 往返後還原 | `toPsi_toTrio` | `toTrio_toPsi` |
| 項的序與矩陣的字典序一致 | `order` | `order` 及往返等式 |
| 至少一次的有限次展開的可達關係一致 | `reach` | `reverse_reach` |
| 共尾性 | `cofinal` | `reverse_cofinal` |
| 秩與項的序數值一致 | `rank_eq_val` | `matrix_rank` |
| 單步展開保持性的反例 | `not_one_step` | `reverse_not_one_step` |
| googology-lean 的 `TransGoals` | `standardGoals` | `reverseGoals` |

設項 $`a`$ 的像經一次展開得到 $`N`$。`cofinal` 保證可選取 $`a`$ 的一次展開結果 $`b`$，
使得從其像經零次或多次展開可到達 $`N`$。另見[秩的說明](../../rank.md)。

單步保持性在兩個方向上都有反例。對 $`\psi_0(\Omega_\omega)[0]=\omega`$，在對應矩陣之間至少要走兩步。
反向上，以複製次數 0 展開 $`(000)(111)`$ 得到空矩陣，而 $`\psi_0(\Omega_\omega)`$ 的一次展開結果中沒有 $`0`$。
因此，通過更換下標使翻譯與展開可交換的性質在兩個方向上都不成立。

## 證明最後的歸納法

[Forest.Complete](Inverse/Forest.lean#L459) 表示存在逆向追溯求值關係的滿射，並且對所有項秩都相等。
由[歸結到最後一次比較](Inverse/VaultReturnLayerConflict.lean)以及
[layered_descent](Inverse/VaultReturnLayerDescent.lean) 得到這一結論。

1. 假設有反例，將範圍縮小到[包含首次出現列差異的位置的分支](Inverse/VaultReturnLayerEdge.lean)。
2. [開始比較](Inverse/VaultReturnLayerStart.lean)，取滿足條件的最後一個節點。
3. 在該處，用 [Core.win](Inverse/VaultReturnLayerBump.lean) 證明左側子列值的序列在字典序上較大。
   若反之，沿著[輸出](Inverse/VaultReturnLayerPair.lean)或[下標](Inverse/VaultReturnLayerWeight.lean)的變化追蹤，就會得到更靠後的節點。
4. 以該節點為起點，[在所有較短的前綴上重建比較條件](Inverse/VaultReturnLayerInner.lean)。
   這樣就在更小的求值調用秩上得到了同一個反例，與歸納假設矛盾。

這裡減小的是賦給矩陣內部求值調用的自然數秩。
`matrix_rank` 左邊則是由整個矩陣的展開關係確定的序數秩。

利用 [rank_inverse_iff](Inverse.lean#L779) 的正向蘊涵，由 `Complete` 推出下降性和共尾性。
通過對公開定理運行 `#print axioms`，確認其依賴的公理共有三條，即 `propext`、`Classical.choice`、`Quot.sound`。
