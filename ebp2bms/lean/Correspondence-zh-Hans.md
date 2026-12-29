[← Back](../README.md) | [Chinese (Simplified)](Correspondence-zh-Hans.md) | [Chinese (Traditional)](Correspondence-zh-Hant.md) | [English](Correspondence.md) | [Japanese](Correspondence-ja.md) | [Korean](Correspondence-ko.md)

# ytosk 求值与标准三元数列在整个定义域上的对应

[Correspondence.lean](Inverse/Correspondence.lean) 汇集了双向转换及其证明。
[此前的说明](README-zh-Hans.md)中作为假设的 `Desc3` 和 `EvalCof`，分别
已在 `Correspondence.descent` 和 `Correspondence.evalCof` 中证明。

## 对应的对象

- 项取自 googology-lean 的 `Term.exbOT.State`，即小于 $`\Omega_1`$ 的所有标准项，包括 $`0`$。
- 矩阵取自 [trio.State](Inverse.lean#L146)，即满足 ytosk 的 `Std` 且排除端点 `SRO` 的全体标准三行矩阵，包括空矩阵。

`toTrio a` 返回项 $`a`$ 对应的矩阵。这一对应由 ytosk 的求值关系 `Val` 确定。
反向的 `toPsi M` 对矩阵 $`M`$ 求值，将项的语法转换为 googology-lean 的表示。

```lean
toTrio a = M ↔ Ytosk.Val M.1 (readTerm a.1)
```

这一等价关系即 `graph`，`equivalence` 给出了两者间的双射。
即使通过 `toAll` 嵌入所有三行矩阵的系统中，像也恰为上述标准矩阵。这就是 `image` 的内容。

## 在 Lean 中使用

按[构建方法](../README-zh-Hans.md#构建方法)放置依赖项，在仓库根目录执行以下命令。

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

前三个例子为 $`3,\omega,\psi_0(\Omega_\omega)`$，依次得到以下矩阵。最后的核对结果为 `true`。

```text
(000)(000)(000)
(000)(100)
(000)(111)
```

`toTrio` 从 1 开始依次增加 [search](Inverse.lean#L942) 的搜索上限。
在某个有限上限下必然成功，每次失败都会使距离成功的最少剩余次数减小。
这个量仅用于终止性证明。项很大时计算会耗时较长。
[Python 版](../inverse.py)是还使用了前缀的另一种实现，这里的终止性证明针对 Lean 版。

## 已证明的性质

| 性质 | 从项到矩阵 | 从矩阵到项 |
|---|---|---|
| 往返后还原 | `toPsi_toTrio` | `toTrio_toPsi` |
| 项的序与矩阵的字典序一致 | `order` | `order` 及往返等式 |
| 至少一次的有限次展开的可达关系一致 | `reach` | `reverse_reach` |
| 共尾性 | `cofinal` | `reverse_cofinal` |
| 秩与项的序数值一致 | `rank_eq_val` | `matrix_rank` |
| 单步展开保持性的反例 | `not_one_step` | `reverse_not_one_step` |
| googology-lean 的 `TransGoals` | `standardGoals` | `reverseGoals` |

设项 $`a`$ 的像经一次展开得到 $`N`$。`cofinal` 保证可选取 $`a`$ 的一次展开结果 $`b`$，
使得从其像经零次或多次展开可到达 $`N`$。另见[秩的说明](../../rank.md)。

单步保持性在两个方向上都有反例。对 $`\psi_0(\Omega_\omega)[0]=\omega`$，在对应矩阵之间至少要走两步。
反向上，以复制次数 0 展开 $`(000)(111)`$ 得到空矩阵，而 $`\psi_0(\Omega_\omega)`$ 的一次展开结果中没有 $`0`$。
因此，通过更换下标使翻译与展开可交换的性质在两个方向上都不成立。

## 证明最后的归纳法

[Forest.Complete](Inverse/Forest.lean#L459) 表示存在逆向追溯求值关系的满射，并且对所有项秩都相等。
由[归结到最后一次比较](Inverse/VaultReturnLayerConflict.lean)以及
[layered_descent](Inverse/VaultReturnLayerDescent.lean) 得到这一结论。

1. 假设有反例，将范围缩小到[包含首次出现列差异的位置的分支](Inverse/VaultReturnLayerEdge.lean)。
2. [开始比较](Inverse/VaultReturnLayerStart.lean)，取满足条件的最后一个节点。
3. 在该处，用 [Core.win](Inverse/VaultReturnLayerBump.lean) 证明左侧子列值的序列在字典序上较大。
   若反之，沿着[输出](Inverse/VaultReturnLayerPair.lean)或[下标](Inverse/VaultReturnLayerWeight.lean)的变化追踪，就会得到更靠后的节点。
4. 以该节点为起点，[在所有较短的前缀上重建比较条件](Inverse/VaultReturnLayerInner.lean)。
   这样就在更小的求值调用秩上得到了同一个反例，与归纳假设矛盾。

这里减小的是赋给矩阵内部求值调用的自然数秩。
`matrix_rank` 左边则是由整个矩阵的展开关系确定的序数秩。

利用 [rank_inverse_iff](Inverse.lean#L779) 的正向蕴涵，由 `Complete` 推出下降性和共尾性。
通过对公开定理运行 `#print axioms`，确认其依赖的公理共有三条，即 `propext`、`Classical.choice`、`Quot.sound`。
