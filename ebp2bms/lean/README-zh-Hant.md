[← Back](../README.md) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 翻譯映射的 Lean 代碼

[翻譯映射](../README-zh-Hant.md) · [數學證明](../README-zh-Hant.md#主定理) · [證明結構與計算實例](Correspondence-zh-Hant.md) · [Python 版](../python/README-zh-Hant.md)

入口為 [Inverse/Correspondence.lean](Inverse/Correspondence.lean)。命名空間為 `Ytosk.Inverse.Correspondence`。
從可數標準項到標準三元數列使用 `toTrio`，逆向使用 `toPsi`。

```lean
import Inverse.Correspondence
open Ytosk.Inverse Ytosk.Inverse.Correspondence

#eval (toTrio (Witness.num 3)).1
#eval (toTrio Witness.low).1
#eval (toTrio Witness.high).1
#eval (toPsi Witness.highM).1 == Witness.high.1

#check graph
#check equivalence
#check matrix_rank
#print axioms Ytosk.Inverse.Correspondence.complete
#print axioms rank_eq_val
```

依次計算 $`3`$、$`\omega`$、$`\psi_0(\Omega_\omega)`$ 的像，最後核對反向轉換。

```text
(000)(000)(000)
(000)(100)
(000)(111)
true
```

## 文件導讀

| 文件 | 作用 |
|---|---|
| [Inverse/Correspondence.lean](Inverse/Correspondence.lean#L14) | 供用戶使用的轉換函數和無額外假設的主定理 |
| [Inverse.lean](Inverse.lean#L35) | 項的表示之間的轉換、展開系統、求值、搜索、個例檢驗 |
| [Ytosk/Val.lean](../../Ytosk/lean/Ytosk/Val.lean#L37) | 將列的求值公式與依賴關係匯總為 `Ytosk.Val` |
| [Ytosk/Term.lean](../../Ytosk/lean/Ytosk/Term.lean) · [OT.lean](../../Ytosk/lean/Ytosk/OT.lean) | 項的運算、標準化、標準形判定 |
| [Ytosk/BMS.lean](../../Ytosk/lean/Ytosk/BMS.lean#L24) · [Eval.lean](../../Ytosk/lean/Ytosk/Eval.lean#L45) | 矩陣的展開與父列計算 |
| [Inverse/Forest.lean](Inverse/Forest.lean#L459) | 將整個定義域上所需的結論匯總為 `Forest.Complete` |
| [Inverse/VaultReturnLayerDescent.lean](Inverse/VaultReturnLayerDescent.lean#L14) | 最後的歸納法和 `full_correspondence` |

[原入口](Inverse.lean#L610)的 `goals` 和 `goalsAll` 以 `Desc3` 和 `EvalCof` 為參數。
目前 [descent 和 evalCof](Inverse/Correspondence.lean#L17-L18) 已證明二者。
具體做法是對 `full_correspondence` 應用 [rank_inverse_iff](Inverse.lean#L779) 的正向蘊涵。
關於包含端點的終止性的歸約見 [terminates_of_desc3](../../Ytosk/lean/Ytosk/V3Top.lean#L611)。

## 主定理

| 數學說明 | 對應聲明 |
|---|---|
| [求值的下降性與共尾性](../proof/zh-Hant/complete.md) | [descent, evalCof](Inverse/Correspondence.lean#L17) |
| [搜索的終止性與正確性](../proof/zh-Hant/graph.md) | [run, toTrio, graph](Inverse/Correspondence.lean#L35) |
| [雙射](../proof/zh-Hant/equivalence.md) | [bijective, toPsi, toPsi_toTrio, toTrio_toPsi, equivalence](Inverse/Correspondence.lean#L57) |
| [像](../proof/zh-Hant/image.md) | [image](Inverse/Correspondence.lean#L182) |
| [序](../proof/zh-Hant/order.md) | [order](Inverse/Correspondence.lean#L85) |
| [可達關係](../proof/zh-Hant/reach.md) | [reach, reverse_reach](Inverse/Correspondence.lean#L81) |
| [雙向共尾性](../proof/zh-Hant/cofinal.md) | [cofinal, reverse_cofinal](Inverse/Correspondence.lean#L101) |
| [秩](../proof/zh-Hant/rank.md) | [rank, rank_eq_val, matrix_rank](Inverse/Correspondence.lean#L115) |
| [單步的反例](../proof/zh-Hant/not_one_step.md) | [not_one_step, reverse_not_one_step](Inverse/Correspondence.lean#L127) |

## googology-lean 的七個項目

[TransGoals](https://github.com/koteitan/googology-lean/blob/main/Googology/Goals/Basic.lean) 的結果
匯總於 [standardGoals](Inverse/Correspondence.lean#L150)、[reverseGoals](Inverse/Correspondence.lean#L156)、[allGoals](Inverse/Correspondence.lean#L187)。

| 項目 | 從可數標準項到標準矩陣 | 從標準矩陣到可數標準項 | 從可數標準項到全體三行矩陣 |
|---|---|---|---|
| 映射 | `toTrio` | `toPsi` | `toAll` |
| 單步展開的保持性 | 有反例 | 有反例 | 有反例 |
| 與展開的可交換性 | 有反例 | 有反例 | 有反例 |
| 單射性 | 已證明 | 已證明 | 已證明 |
| 滿射性 | 已證明 | 已證明 | 端點沒有原像 |
| 共尾性 | 已證明 | 已證明 | 已證明 |
| 秩保持性 | 已證明 | 已證明 | 已證明 |

## 與其他形式化成果的銜接

- [read_lt 和 read_ot](Inverse.lean#L51) 核對 `googology-lean` 和 `Ytosk` 中項的序與標準性。
- [bm4_wf 和 bm4_rank](Inverse.lean#L227) 使用 `googology-lean` 的矩陣良基性和秩。
  複製次數 $`n+1`$ 對應於 `bmsAllL 2` 的下標 $`n`$。通過反復刪除末列即可到達複製次數為 $`0`$ 時所得的前綴。
- [Witness](Inverse.lean#L386) 處理反例中的兩個矩陣，[自然數示例](Inverse.lean#L684)處理由零列排列而成的矩陣。
- [search](Inverse.lean#L931) 是有界搜索。成功時的正確性見 `search_sound`，單射性見 `search_injective`，增大上限仍保持成功見 `searchFrom_mono`，使搜索成功的上限的存在性見 `search_total`。

## 構建與個別轉換結果的檢驗

按照[構建方法](../README-zh-Hant.md#構建方法)構建主定理。
如需檢驗個別轉換結果，請在 `trio/` 中運行[證明生成器](../python/certificate.py)，然後用 Lean 檢驗生成的文件。

```sh
python3 -m ebp2bms.python.certificate 'psi(W_w)' > /tmp/YtoskExample.lean
cd ebp2bms/lean
lake env lean /tmp/YtoskExample.lean
```

[evaluate_val](Inverse.lean#L882) 保證用列數的 $`2`$ 倍次迭代即可求值。
[checkTrace_iff](Inverse.lean#L901) 還表明，對於正確的對應存在能通過檢驗的展開步驟。
檢驗對象是具體的展開步驟、標準性及求值結果。整個 Python 搜索的終止性及字符串解析不在檢驗範圍內。
較大的表達式可能達到計算量上限，請確認檢驗的退出碼為 `0`。
