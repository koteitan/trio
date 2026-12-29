[← Back](../README.md) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 从扩展 Buchholz ψ 函数到三元数列系统终止性的翻译映射

[课题与成果](../README-zh-Hans.md) · [转换映射的定义沿革](history-zh-Hans.md) · [主定理](#主定理) · [对应表](sheet/0/README.md) · [计算实例](python/README-zh-Hans.md) · [参考文献](#参考文献)

我们以 [hemisemidemipresent/bms](https://github.com/hemisemidemipresent/bms) 中 `BMSMatrixAnalysis` 的方法 [`finalOrdinal(true)`](https://github.com/hemisemidemipresent/bms/blob/3a36161111bd835a7dcfbf8321826a79d939387c/src/lib/BMSMatrixAnalysis.js#L170-L179) 为基础，定义了一个求值映射，把小于 SRO 的标准三元数列 $`M`$ 翻译为扩展 Buchholz ψ 函数的可数标准项 $`E(M)`$。
本文将标准化改为[在每一步计算中进行](history-zh-Hans.md#标准化的时机)，并用 Lean 形式化证明了这一求值映射的正确性。
此外，我们定义了把可数标准项 $`X`$ 翻译为标准三元数列 $`F(X)`$ 的逆映射，并证明了[二者互为逆映射](proof/zh-Hans/equivalence.md)。

下表给出一些例子。每列的三个分量按行号顺序排列。

| $`X`$ | $`F(X)`$ |
|---|---|
| $`0`$ | $`\varnothing`$ |
| $`1`$ | $`(0,0,0)`$ |
| $`2`$ | $`(0,0,0)(0,0,0)`$ |
| $`\omega`$ | $`(0,0,0)(1,0,0)`$ |
| $`\varepsilon_0=\psi_0(\Omega_1)`$ | $`(0,0,0)(1,1,0)`$ |
| $`\psi_0(\Omega_\omega)`$ | $`(0,0,0)(1,1,1)`$ |

每次展开都会使 $`E(M)`$ 严格减小。此外，从 $`F(X)`$ 开始展开所确定的秩恰好是 $`X`$ 所表示的序数。

## 扩展 Buchholz ψ 函数对应的序数记号的定义

用 $`\mathrm{Ord}`$ 表示所有序数构成的类，$`T`$ 表示所有项，所有小于 $`\Omega_1`$ 的标准项组成 $`\mathcal P`$。

```math
\begin{array}{lrcl}
\text{坍缩函数} & \psi\colon \mathrm{Ord}\times\mathrm{Ord} & \to & \mathrm{Ord} \cr
 & (v,\alpha) & \mapsto & \psi_v(\alpha) \cr
 & & & \cr
\text{序数赋值} & \lVert\,\cdot\,\rVert\colon T & \to & \mathrm{Ord} \cr
 & X & \mapsto & \lVert X\rVert \cr
 & & & \cr
\text{基本序列的定义域} & \mathrm{dom}\colon T & \to & T \cr
 & X & \mapsto & \mathrm{dom}(X) \cr
 & & & \cr
\text{基本序列} & [\,]\colon T\times T & \to & T \cr
 & (X,Y) & \mapsto & X[Y] \cr
 & & & \cr
\text{按自然数展开} & [\,]\colon (\mathcal P\setminus\{0\})\times\mathbb N & \to & \mathcal P \cr
 & (X,n) & \mapsto & X[n]
\end{array}
```

[坍缩函数、项、序、标准形及基本序列的定义](proof/zh-Hans/psi.md)

## 三元数列系统的定义

用 $`\mathcal T`$ 表示所有三元数列。求父列时固定一个有 $`\ell`$ 列的矩阵 $`M`$，列号集合记为 $`I_M=\{i\in\mathbb N\mid i\lt \ell\}`$。
无父列记为 $`\bot`$。展开时复制次数 $`n`$ 允许取 $`0`$。

```math
\begin{array}{lrcl}
\text{父列} & P_M\colon \{0,1,2\}\times I_M & \to & I_M\cup\{\bot\} \cr
 & (r,i) & \mapsto & P_r(i) \cr
 & & & \cr
\text{展开} & [\,]\colon (\mathcal T\setminus\{\varnothing\})\times\mathbb N & \to & \mathcal T \cr
 & (M,n) & \mapsto & M[n]
\end{array}
```

[父列、祖先列、展开及标准三元数列的定义](proof/zh-Hans/tss.md)

## 翻译映射的定义

从[标准三元数列](proof/zh-Hans/tss.md#标准三元数列)的集合 $`\mathcal S`$ 中去掉端点 $`S`$ 后，所得集合记为 $`\mathcal M=\mathcal S\setminus\{S\}`$。
翻译记为 $`F`$，求值记为 $`E`$。

```math
\begin{array}{lrcl}
\text{翻译映射} & F\colon \mathcal P & \to & \mathcal M \cr
 & X & \mapsto & F(X) \cr
 & & & \cr
\text{求值映射} & E\colon \mathcal M & \to & \mathcal P \cr
 & M & \mapsto & E(M)
\end{array}
```

[翻译映射和求值的定义](proof/zh-Hans/translation.md)

### 研究沿革

2020年，Ytosk 在 Fandom 的文章中提出了从小于 SRO 的标准三元数列求出扩展 Buchholz $`\psi`$ 项的方法。
2024年，Ytosk 在 Miro 的“BMS analysis”白板（未公开）上进一步完善了定义，用流程图描述了递归求各列下标和值的步骤。
2026年，hemisemidemipresent 发布了可视化各列下标和值的计算过程的 JavaScript 版本。

本研究以 JavaScript 版为基础，定义了在每一步计算中将项标准化的求值映射 $`E`$。
进一步地，给定项 $`X`$，我们构造了搜索满足 $`E(M)=X`$ 的矩阵 $`M`$ 的翻译映射 $`F`$，并证明了二者互为逆映射。

[转换映射的定义沿革与各资料的比较](history-zh-Hans.md)

## 证明

一次展开记为 $`\to`$，至少一次的有限次展开记为 $`\to^+`$，允许零次的有限次展开记为 $`\to^*`$。
以下设 $`X,Y\in\mathcal P`$，$`M,N\in\mathcal M`$。

### 主定理

| 定理及证明 | 命题 |
|---|---|
| [求值的下降性与共尾性](proof/zh-Hans/complete.md) | 若 $`M\ne\varnothing`$，则 $`E(M[n])\lt E(M)`$。对任意 $`X\lt E(M)`$，存在 $`n`$ 使得 $`X\leq E(M[n])`$。 |
| [搜索的终止性与正确性](proof/zh-Hans/graph.md) | 可在有限步内求出 $`F(X)`$，且 $`F(X)=M\iff E(M)=X`$。 |
| [双射](proof/zh-Hans/equivalence.md) | $`E(F(X))=X`$ 且 $`F(E(M))=M`$。 |
| [像的刻画](proof/zh-Hans/image.md) | 在全体三行矩阵中有 $`F(\mathcal P)=\mathcal S\setminus\{S\}`$。 |
| [序的一致性](proof/zh-Hans/order.md) | $`X\lt Y\iff F(X)\lt _{\mathrm{lex}}F(Y)`$。 |
| [有限次展开的可达关系](proof/zh-Hans/reach.md) | $`X\to^+Y\iff F(X)\to^+F(Y)`$。 |
| [双向共尾性](proof/zh-Hans/cofinal.md) | 若 $`F(X)\to N`$，则存在 $`Y`$ 使得 $`X\to Y`$ 且 $`F(Y)\to^*N`$。反向也成立。 |
| [秩的一致性](proof/zh-Hans/rank.md) | $`\mathrm{rk}(F(X))=\mathrm{rk}(X)=\lVert X\rVert`$。 |
| [单步保持性与可交换性的反例](proof/zh-Hans/not_one_step.md) | 在两个方向上，一步都不一定映为一步。 |
| [标准三元数列的终止性](proof/zh-Hans/termination.md) | 即使从 $`S`$ 开始，也不可能无限展开。 |

最后一项终止性证明使用了已知的良基性。[构造性证明这一课题](../README-zh-Hans.md#终止性的构造性证明)仍未完成。

## lean

### 公理与前提

主定理依赖三条公理，即 `propext`、`Classical.choice`、`Quot.sound`。
我们用到 [googology-lean](https://github.com/koteitan/googology-lean) 中证明的三行矩阵和可数标准项的良基性、基本序列的共尾性以及项的秩与其序数值的一致性。
[求值的下降性与共尾性](lean/Inverse/Correspondence.lean#L14-L18)已经证明，无需额外假设。

证明的对象是[每一步都进行标准化的求值关系](../Ytosk/lean/Ytosk/Val.lean#L37-L70)。
证明范围未涵盖与 [ytosk 原文](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO)中最小性条件的等价性，也未涵盖整个 Python 程序的正确性。

### Lean 代码

[Lean 代码及定理一览](lean/README-zh-Hans.md)

### 构建方法

使用 Lean 自带的 Lake。[lean-toolchain](lean/lean-toolchain) 指定的 Lean 版本为 `v4.30.0`。

根据[依赖配置](lean/lakefile.toml)，将 [googology-lean](https://github.com/koteitan/googology-lean) 放在与 `trio/` 相同的父目录中，并命名为 `googology-lean-main/`。
如尚未下载，请在 `trio/` 中执行以下命令。

```sh
git clone https://github.com/koteitan/googology-lean.git ../googology-lean-main
```

在 `trio/` 中执行以下步骤，构建[主定理](lean/Inverse/Correspondence.lean)及其依赖项。

```sh
cd ebp2bms/lean
lake build Inverse.Correspondence
```

如需构建整个库，请在同一 `ebp2bms/lean/` 目录中执行 `lake build`。

## Python 代码

[Python 版使用方法](python/README-zh-Hans.md)

## 参考文献

### 定义和翻译映射的出处

| 作者与资料 | 本文参考的内容 |
|---|---|
| Googology Wiki, [Extended Buchholz's function](https://googology.miraheze.org/wiki/Extended_Buchholz%27s_function) | Denis Maksudov 的扩展。闭包 $`C_v(\alpha)`$ 与坍缩函数 $`\psi_v(\alpha)`$ 的定义。 |
| P進大好きbot《[扩展 Buchholz OCF 对应的序数记号](https://googology.fandom.com/ja/wiki/ユーザーブログ:P進大好きbot/拡張Buchholz_OCFに伴う順序数表記)》，巨大数研究 Wiki，2018年6月9日 | 项及其序、序数赋值、标准形、$`\mathrm{dom}(X)`$ 及基本序列 $`X[Y]`$。 |
| BashicuHyudora《[用 BASIC 语言整理巨大数](https://googology.fandom.com/ja/wiki/ユーザーブログ:BashicuHyudora/BASIC言語による巨大数のまとめ?oldid=15603)》，巨大数研究 Wiki | Bashicu 矩阵系统展开规则 BM4 的原始出处。 |
| Koteitan《[Bashicu 矩阵的数学定义](https://googology.fandom.com/ja/wiki/ユーザーブログ:Koteitan/バシク行列の数式的定義)》，巨大数研究 Wiki，2018年9月22日 | 父列、复制区间、上升量和上升矩阵。本文在三元数列的展开中采用了三行的情形。 |
| Ytosk, [Algorithm that changes BMS matrices into ordinals up to SRO](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO), Googology Wiki, 2020年9月6日 | 端点 $`S`$ 及根据各列的下标和值对矩阵求值的方法。 |
| Ytosk, Miro“BMS analysis”白板上的流程图（未公开），2024年6月3日 | 递归求各列的升级目标、下标和值的步骤。 |
| [hemisemidemipresent/bms](https://github.com/hemisemidemipresent/bms)，[2026年5月19日版](https://github.com/hemisemidemipresent/bms/tree/3a36161111bd835a7dcfbf8321826a79d939387c) | 求值映射 $`E`$ 所依据的 JavaScript 实现。`finalOrdinal(true)` 依次累加各零列的值，最后对和进行标准化。 |

### 证明所参考的论文与讲义

- W. Buchholz, [A new system of proof-theoretic ordinal functions](https://epub.ub.uni-muenchen.de/3841/), *Annals of Pure and Applied Logic* **32** (1986), 195–207. 证明基本序列的各展开结果为标准项时用到了第3节的引理3.2–3.6。扩展版还考察下标本身的分量。
- T. Arai, [Wellfoundedness proof with the maximal distinguished set](https://arxiv.org/abs/2211.08619), 2022. 参考了利用最大区别集证明标准项良基性的方法。
- T. Arai, [Lectures on Ordinal Analysis](https://arxiv.org/abs/2304.00246), 2023. 将第3节的闭包和归纳法应用于扩展 Buchholz 项。[良基性证明](../Ytosk/wf.md)中列出了引理的对应关系。
- T. J. Carlson, [Elementary patterns of resemblance](https://www.sciencedirect.com/science/article/pii/S0168007200000403), *Annals of Pure and Applied Logic* **108** (2001), 19–77. 本文所用的矩阵良基性证明中，赋予各列的序数之间的关系以此为基础。

### 使用的形式化成果与实现

- [koteitan/bms-elem-pattern](https://github.com/koteitan/bms-elem-pattern) 用 Carlson 的初等子结构关系证明了 Bashicu 矩阵系统的终止性。另见[三行情形的说明](https://github.com/koteitan/bms-elem-pattern/blob/main/proof/tss/README.md)。
- 来自 [koteitan/googology-lean](https://github.com/koteitan/googology-lean) 的结果包括[可数标准项的基本序列、共尾性与秩](https://github.com/koteitan/googology-lean/blob/main/Googology/Notation/ExBuchholz/README-ja.md)，以及[将上述终止性证明推广到任意矩阵的结果](https://github.com/koteitan/googology-lean/blob/main/Googology/Notation/BMS/Any.lean)。
- [hemisemidemipresent/bms](https://github.com/hemisemidemipresent/bms) 是用递归式计算 Ytosk 的求值函数时所参考的 JavaScript 实现。
