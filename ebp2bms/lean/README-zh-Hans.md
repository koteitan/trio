[← Back](../README.md) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 翻译映射的 Lean 代码

[翻译映射](../README-zh-Hans.md) · [数学证明](../README-zh-Hans.md#主定理) · [证明结构与计算实例](Correspondence-zh-Hans.md) · [Python 版](../python/README-zh-Hans.md)

入口为 [Inverse/Correspondence.lean](Inverse/Correspondence.lean)。命名空间为 `Ytosk.Inverse.Correspondence`。
从可数标准项到标准三元数列使用 `toTrio`，逆向使用 `toPsi`。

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

依次计算 $`3`$、$`\omega`$、$`\psi_0(\Omega_\omega)`$ 的像，最后核对反向转换。

```text
(000)(000)(000)
(000)(100)
(000)(111)
true
```

## 文件导读

| 文件 | 作用 |
|---|---|
| [Inverse/Correspondence.lean](Inverse/Correspondence.lean#L14) | 供用户使用的转换函数和无额外假设的主定理 |
| [Inverse.lean](Inverse.lean#L35) | 项的表示之间的转换、展开系统、求值、搜索、个例检验 |
| [Ytosk/Val.lean](../../Ytosk/lean/Ytosk/Val.lean#L37) | 将列的求值公式与依赖关系汇总为 `Ytosk.Val` |
| [Ytosk/Term.lean](../../Ytosk/lean/Ytosk/Term.lean) · [OT.lean](../../Ytosk/lean/Ytosk/OT.lean) | 项的运算、标准化、标准形判定 |
| [Ytosk/BMS.lean](../../Ytosk/lean/Ytosk/BMS.lean#L24) · [Eval.lean](../../Ytosk/lean/Ytosk/Eval.lean#L45) | 矩阵的展开与父列计算 |
| [Inverse/Forest.lean](Inverse/Forest.lean#L459) | 将整个定义域上所需的结论汇总为 `Forest.Complete` |
| [Inverse/VaultReturnLayerDescent.lean](Inverse/VaultReturnLayerDescent.lean#L14) | 最后的归纳法和 `full_correspondence` |

[原入口](Inverse.lean#L610)的 `goals` 和 `goalsAll` 以 `Desc3` 和 `EvalCof` 为参数。
目前 [descent 和 evalCof](Inverse/Correspondence.lean#L17-L18) 已证明二者。
具体做法是对 `full_correspondence` 应用 [rank_inverse_iff](Inverse.lean#L779) 的正向蕴涵。
关于包含端点的终止性的归约见 [terminates_of_desc3](../../Ytosk/lean/Ytosk/V3Top.lean#L611)。

## 主定理

| 数学说明 | 对应声明 |
|---|---|
| [求值的下降性与共尾性](../proof/zh-Hans/complete.md) | [descent, evalCof](Inverse/Correspondence.lean#L17) |
| [搜索的终止性与正确性](../proof/zh-Hans/graph.md) | [run, toTrio, graph](Inverse/Correspondence.lean#L35) |
| [双射](../proof/zh-Hans/equivalence.md) | [bijective, toPsi, toPsi_toTrio, toTrio_toPsi, equivalence](Inverse/Correspondence.lean#L57) |
| [像](../proof/zh-Hans/image.md) | [image](Inverse/Correspondence.lean#L182) |
| [序](../proof/zh-Hans/order.md) | [order](Inverse/Correspondence.lean#L85) |
| [可达关系](../proof/zh-Hans/reach.md) | [reach, reverse_reach](Inverse/Correspondence.lean#L81) |
| [双向共尾性](../proof/zh-Hans/cofinal.md) | [cofinal, reverse_cofinal](Inverse/Correspondence.lean#L101) |
| [秩](../proof/zh-Hans/rank.md) | [rank, rank_eq_val, matrix_rank](Inverse/Correspondence.lean#L115) |
| [单步的反例](../proof/zh-Hans/not_one_step.md) | [not_one_step, reverse_not_one_step](Inverse/Correspondence.lean#L127) |

## googology-lean 的七个项目

[TransGoals](https://github.com/koteitan/googology-lean/blob/main/Googology/Goals/Basic.lean) 的结果
汇总于 [standardGoals](Inverse/Correspondence.lean#L150)、[reverseGoals](Inverse/Correspondence.lean#L156)、[allGoals](Inverse/Correspondence.lean#L187)。

| 项目 | 从可数标准项到标准矩阵 | 从标准矩阵到可数标准项 | 从可数标准项到全体三行矩阵 |
|---|---|---|---|
| 映射 | `toTrio` | `toPsi` | `toAll` |
| 单步展开的保持性 | 有反例 | 有反例 | 有反例 |
| 与展开的可交换性 | 有反例 | 有反例 | 有反例 |
| 单射性 | 已证明 | 已证明 | 已证明 |
| 满射性 | 已证明 | 已证明 | 端点没有原像 |
| 共尾性 | 已证明 | 已证明 | 已证明 |
| 秩保持性 | 已证明 | 已证明 | 已证明 |

## 与其他形式化成果的衔接

- [read_lt 和 read_ot](Inverse.lean#L51) 核对 `googology-lean` 和 `Ytosk` 中项的序与标准性。
- [bm4_wf 和 bm4_rank](Inverse.lean#L227) 使用 `googology-lean` 的矩阵良基性和秩。
  复制次数 $`n+1`$ 对应于 `bmsAllL 2` 的下标 $`n`$。通过反复删除末列即可到达复制次数为 $`0`$ 时所得的前缀。
- [Witness](Inverse.lean#L386) 处理反例中的两个矩阵，[自然数示例](Inverse.lean#L684)处理由零列排列而成的矩阵。
- [search](Inverse.lean#L931) 是有界搜索。成功时的正确性见 `search_sound`，单射性见 `search_injective`，增大上限仍保持成功见 `searchFrom_mono`，使搜索成功的上限的存在性见 `search_total`。

## 构建与个别转换结果的检验

按照[构建方法](../README-zh-Hans.md#构建方法)构建主定理。
如需检验个别转换结果，请在 `trio/` 中运行[证明生成器](../python/certificate.py)，然后用 Lean 检验生成的文件。

```sh
python3 -m ebp2bms.python.certificate 'psi(W_w)' > /tmp/YtoskExample.lean
cd ebp2bms/lean
lake env lean /tmp/YtoskExample.lean
```

[evaluate_val](Inverse.lean#L882) 保证用列数的 $`2`$ 倍次迭代即可求值。
[checkTrace_iff](Inverse.lean#L901) 还表明，对于正确的对应存在能通过检验的展开步骤。
检验对象是具体的展开步骤、标准性及求值结果。整个 Python 搜索的终止性及字符串解析不在检验范围内。
较大的表达式可能达到计算量上限，请确认检验的退出码为 `0`。
