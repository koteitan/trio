[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/complete.md) | [Chinese (Traditional)](../zh-Hant/complete.md) | [English](../en/complete.md) | [Japanese](../ja/complete.md) | [Korean](../ko/complete.md)

# 求值的下降性与共尾性

[主定理一览](../../README-zh-Hans.md#主定理)

设 $`M\in\mathcal M`$。$`E(M)`$ 是唯一确定的可数标准项，且若 $`M\ne\varnothing`$，则以下命题成立。

- 对任意 $`n\in\mathbb N`$，有 $`E(M[n])\lt E(M)`$。
- 若 $`X\in\mathcal P`$ 且 $`X\lt E(M)`$，则存在 $`n\in\mathbb N`$ 使得 $`X\leq E(M[n])`$。

## 证明

### 求值结果唯一确定

对有 $`\ell`$ 列的矩阵，要求的值为 $`v_0,o_0,\ldots,v_{\ell-1},o_{\ell-1}`$，共 $`2\ell`$ 个。
当值 $`u`$ 的公式引用 $`w`$ 时，记为 $`u\succ w`$。
在[列的下标与值](translation.md#列的下标与值)的公式中，仅将实际用到的项计为引用目标。

这里使用关于标准矩阵依赖关系的引理。对于从 $`S`$ 展开至少一次得到的矩阵，存在一种自然数编号，使得若 $`u\succ w`$ 则 $`h(u)\gt h(w)`$，把这种编号记为 $`h`$。对从 $`S`$ 开始的展开次数作归纳可证这一引理。

- 首次展开 $`S[n]`$ 时有 $`\ell=1+3n`$。除零列的下标外，引用其他列时，引用的都是右侧的列或零列的下标。因此按以下方式编号。
  - $`h(v_0)=0`$。
  - 若 $`0\lt i\lt \ell`$，则 $`h(v_i)=2(\ell-i)`$。
  - 若 $`0\leq i\lt \ell`$，则 $`h(o_i)=2(\ell-i)+1`$。
- 当展开结果为前缀时，将编号限制到剩余各列。这包括删除末尾零列和复制次数为 $`0,1`$ 两种情形。
- 若复制次数至少为 $`2`$，根据展开所用的行 $`t`$ 延伸编号。在 $`t=0`$ 时依次排列副本，在 $`t=1`$ 时对复制次数作归纳。在 $`t=2`$ 时，即使把下标公式中对孙列值的引用也计入，仍可保持编号的大小关系。

按 $`h`$ 从小到大依次计算即可确定所有值。假设有两种赋值，在值不同的位置中取 $`h`$ 最小者。该位置所引用的值全部相同，又代入同一公式，矛盾。
此外，将 $`h(u)`$ 替换为 $`\#\{w\mid h(w)\lt h(u)\}`$ 可使所有编号都小于 $`2\ell`$。

### 用于与矩阵比较的辅助序列

将[主定理中使用的基本序列](psi.md#基本序列)记为 $`X[k]`$，将用于与矩阵求值结果比较的辅助序列记为 $`X\langle k\rangle`$。
后者的对角化从 $`0`$ 开始。对于标准项和允许的下标，作如下递归。

- 在 $`X=\psi_A(B)`$、$`d(B)=\Omega_{\mu+1}`$、$`A\leq\mu`$ 的情形下，定义如下。
  - $`\gamma_0=0`$。
  - $`\gamma_{k+1}=\psi_\mu(B\langle\gamma_k\rangle)`$。
  - $`X\langle k\rangle=\psi_A(B\langle\gamma_k\rangle)`$。
- 其他情形使用基本序列的相应规则，右边递归进行的展开也用辅助序列。

例如，若 $`X=\varepsilon_0=\psi_0(\Omega_1)`$，由于 $`\Omega_1[Y]=Y`$，有

```math
X[0]=\psi_0(\psi_0(0))=\omega,\qquad
X\langle 0\rangle=\psi_0(0)=1.
```

这里需要的是辅助序列在 $`X`$ 以下共尾。无需两序列在同一下标处相等。

### 比较展开所用的引理

对 $`M\in\mathcal M\setminus\{\varnothing\}`$，这里使用的矩阵比较引理给出 $`E(M)\in\mathcal P`$ 以及以下双边估计。

```math
\forall k\in\mathbb N\ \exists n\geq k+2,\qquad
E(M)\langle k\rangle\leq E(M[n])\lt E(M).
\tag{1}
```

对每个 $`k`$，该引理只要求选出一个展开结果。证明的核心是当追加一列使已有列的下标也发生变化时如何比较。下面说明比较所用的归纳结构。

#### 以零列分隔的和

将第 $`0`$ 行分量为 $`0`$ 的列称为根。在标准矩阵中，这样的列都是零列。记仅含第一个根的初始区间为 $`A`$，从下一个根开始的部分为 $`B`$。同时证明每个根的值是标准主项，且从左向右按非增顺序排列。

- 若 $`B=\varnothing`$，根的值 $`o_0`$ 就是矩阵的值。
- 若 $`B\ne\varnothing`$，由于 $`B`$ 首列为零列，在 $`B`$ 内搜索父列不会越过其左边界。从边界左侧看，零列也不会成为提升下标的列。因此
  - $`(A\mathbin{\frown}B)[n]=A\mathbin{\frown}B[n]`$。
  - $`E(A\mathbin{\frown}B)=E(A)+E(B)`$。右边的主项按非增顺序排列，故加法不会消去左侧的主项。

现在设 $`Q=E(A)`$。由 $`B`$ 上的下降性可得 $`Q+E(B[n])\lt Q+E(B)`$。
对 $`X\lt Q+E(B)`$ 的共尾性也分两种情形。

- 若 $`X\leq Q`$，则任意 $`n`$ 均满足 $`X\leq Q+E(B[n])`$。
- 若 $`Q\lt X`$，由主项的字典序可写成 $`X=Q+Y`$、$`Y\lt E(B)`$。利用 $`B`$ 的共尾性，选取满足 $`Y\leq E(B[n])`$ 的 $`n`$。

只有一个根的矩阵在展开后产生多个根的情形是 $`p=t=0`$。此时上升量均为 $`0`$，故去掉末列的区间原样重复。因此最初排列的是相等的主项。之后只要仅展开右侧部分，该部分的首个主项就不会超过 $`Q`$。于是可反复应用上述关于和的论证。

#### 只有一个根时的比较

对不超过 $`(0,0,0)(1,1,1)(1,1,0)`$ 的范围应用初始区间的比较引理。下面说明在更大范围内比较子列序列的归纳要点。

比较长度为 $`p`$ 的前缀与在其后追加一列所得的矩阵。对两者均计入和的已有子列，只有在前缀中最后计入的那个子列的值可能增大。事实上，若更右侧仍有计入的子列，则截至该子列的部分已确定了左侧的值。

记两组子列值的序列为 $`L,R`$，公共前缀为 $`P`$。若 $`L`$ 在字典序上较大，则有以下两种情形。

- 若 $`R`$ 是 $`L`$ 的真前缀，则仅左侧还有主项剩余。
- 否则，可写成 $`L=P\mathbin{\frown}(\psi_U(V))\mathbin{\frown}L'`$、$`R=P\mathbin{\frown}(R_0)\mathbin{\frown}R'`$、$`R_0\lt \psi_U(V)`$。

在后一情形下考察[标准化](translation.md#标准化)对比较的影响。记外层下标为 $`A`$，处理完 $`P`$ 后得到的参数为 $`B`$。刚处理完左侧首个不同的主项时，参数 $`B'`$ 如下。

- 若 $`B\lt V`$ 且 $`\Omega_A\lt \psi_U(V)`$，令 $`D=K_{U\oplus1}(V)`$，则 $`B'=D\oplus(\psi_U(V)\ominus\psi_U(D))`$。
- 否则，$`B'=B\oplus\psi_U(V)`$。

若两序列各自由非增排列的标准主项组成，要使标准化后左侧参数不大于右侧，在右侧从 $`R_0`$ 起必须有满足以下条件的主项 $`\psi_W(Z)`$。

```math
A\leq W\lt U,\qquad B'\leq Z.
```

这就是不能只比较首个差异就结束的原因。需要跟踪右侧下标较小的主项包含较大参数的情形。

#### 将比较转移到更小编号的归纳法

记左右两侧所比较部分的起点为 $`x,y`$，到首个差异为止的长度为 $`u`$。对 $`0\leq q\lt u`$，记对应列逐行之差为 $`\delta_r(q)=a_{r,y+q}-a_{r,x+q}`$。比较条件包括以下各项。

- $`\delta_0(q)=\delta_0(0)`$、$`\delta_2(q)=0`$、$`\delta_1(q)\geq0`$。
- 若 $`x+i\preceq_0 x+j`$ 且 $`j\lt u`$，则 $`\delta_1(j)\leq\delta_1(i)`$。
- 若 $`x+i\preceq_1 x+j`$ 且 $`j\lt u`$，则 $`\delta_1(j)=\delta_1(i)`$。

在通往差异点的分支上，取两侧第 $`2`$ 行均为 $`0`$ 且保持子列对应关系和下标上下界的最后一个位置 $`z\lt u`$。若此处左侧的子列值序列在字典序上不更大，则沿下一个子列或使下标增大的孙列继续走，可在更右侧找到保持条件的位置。这与 $`z`$ 的最大性矛盾。

以此比较为起点，将开始位置移至 $`(x+z,y+z)`$。长度为 $`q\leq u-z`$ 的新前缀对应原来长度为 $`z+q`$ 的前缀的尾部。事实上，新差值为 $`\delta'_r(i)=\delta_r(z+i)`$，限制范围后上述等式和不等式仍成立。由较短前缀的子列对应关系和上下界引理，再次得到相同的比较条件。

因为新的比较位置是沿原求值的引用到达的，所以其编号按 $`h`$ 严格减小。应用于编号最小的反例即得矛盾。
在此比较中，对真前缀使用关于矩阵长度的归纳法，在同一矩阵内部使用关于引用编号的归纳法。下面由比较引理推出两个结论。

### 对所有复制次数的下降性

利用标准矩阵展开关系的已知良基性，假设对从 $`M`$ 至少展开一次得到的矩阵，下降性成立。
若 $`i\leq n`$，则 $`M[i]`$ 是 $`M[n]`$ 的前缀。复制次数为 $`1`$ 的展开可逐列删除末列，故 $`M[n]\to^* M[i]`$。

任取 $`i`$，在 $`(1)`$ 中令 $`k=i`$ 并选取 $`n`$。对从 $`M[n]`$ 开始的路径应用归纳假设，得

```math
E(M[i])\leq E(M[n])\lt E(M).
```

第一个不等式也允许 $`M[i]=M[n]`$ 的情形。

### 共尾性

设 $`X\lt E(M)`$。由辅助序列的性质可取满足 $`X\leq E(M)\langle k\rangle`$ 的 $`k`$。

- 若 $`E(M)`$ 是后继项，则紧邻其前的项不小于 $`X`$，故取 $`k=0`$ 即可。
- 若 $`E(M)`$ 是极限项，则使用辅助序列的共尾性。

对此 $`k`$ 取 $`(1)`$ 中的 $`n`$，可得 $`X\leq E(M)\langle k\rangle\leq E(M[n])`$。
对空矩阵有 $`E(\varnothing)=0`$。

## Lean 链接

- [求值的存在性](../../../Ytosk/lean/Ytosk/V3Total.lean#L57)
- [求值结果的唯一性](../../../Ytosk/lean/Ytosk/Val.lean#L176)
- [编号的压缩与求值次数](../../lean/Inverse.lean#L850)
- [辅助序列的定义](../../../Ytosk/lean/Ytosk/FS.lean#L59)
- [辅助序列的共尾性](../../../Ytosk/lean/Ytosk/WfCof.lean#L68)
- [以零列为界的和的求值](../../lean/Inverse/Stack.lean#L52)
- [和的下降性与共尾性](../../lean/Inverse/Stack.lean#L113)
- [一个根产生多个根的情形](../../lean/Inverse/Forest.lean#L126)
- [按根分解及归纳法](../../lean/Inverse/Forest.lean#L425)
- [前缀中最后一个子列](../../lean/Inverse/VaultReturnTree.lean#L21)
- [标准化前后的比较](../../lean/Inverse/VaultReturnLevelStep.lean#L36)
- [对应列的逐行差值](../../lean/Inverse/VaultReturnLayer.lean#L14)
- [限制到子序列](../../lean/Inverse/VaultReturnLayerGap.lean#L70)
- [最后位置处的比较](../../lean/Inverse/VaultReturnLayerBump.lean#L168)
- [限制到较短前缀](../../lean/Inverse/VaultReturnLayerInner.lean#L242)
- [最后的归纳法](../../lean/Inverse/VaultReturnLayerDescent.lean#L14)
- [利用比较引理进行归约](../../lean/Inverse/Remaining.lean#L58)
- [下降性与共尾性](../../lean/Inverse/Correspondence.lean#L14)
