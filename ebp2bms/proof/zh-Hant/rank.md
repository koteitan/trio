[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/rank.md) | [Chinese (Traditional)](../zh-Hant/rank.md) | [English](../en/rank.md) | [Japanese](../ja/rank.md) | [Korean](../ko/rank.md)

# 展開的秩與序數值的一致性

[主定理一覽](../../README-zh-Hant.md#主定理)

對 $`X\in\mathcal P`$、$`M\in\mathcal M`$ 有

```math
\mathrm{rk}_{\mathcal M}(F(X))
=\mathrm{rk}_{\mathcal P}(X)
=\lVert X\rVert,\qquad
\mathrm{rk}_{\mathcal M}(M)=\lVert E(M)\rVert.
```

## 證明

對良基的展開關係，利用展開結果的秩遞歸定義其秩。為簡化記號，以下將兩種秩都記為 $`r`$。

- 若 $`A`$ 已停止，則 $`r(A)=0`$。
- 否則，$`r(A)=\sup\{r(B)+1\mid A\to B\}`$。

因此，若 $`A\to^+B`$ 則 $`r(B)\lt r(A)`$，若 $`A\to^*B`$ 則 $`r(B)\leq r(A)`$。

對從 $`X`$ 出發的展開使用良基歸納法證明 $`r(F(X))=r(X)`$。
對所有 $`X\to Y`$ 假設 $`r(F(Y))=r(Y)`$。

### 矩陣的秩不超過項的秩

任取 $`F(X)\to N`$。由[共尾性](cofinal.md)，存在滿足 $`X\to Y`$ 且 $`F(Y)\to^*N`$ 的 $`Y`$。因此，

```math
r(N)+1\leq r(F(Y))+1=r(Y)+1\leq r(X).
```

對所有 $`N`$ 取上確界即得 $`r(F(X))\leq r(X)`$。

### 項的秩不超過矩陣的秩

任取 $`X\to Y`$。由[可達關係的一致性](reach.md)可得 $`F(X)\to^+F(Y)`$。因此，

```math
r(Y)+1=r(F(Y))+1\leq r(F(X)).
```

對所有 $`Y`$ 取上確界即得 $`r(X)\leq r(F(X))`$。由兩個不等式知兩種秩相等。

### 與項所表示的序數一致

使用可數標準項構造的兩條已知性質。標準項的序與序數值的大小關係一致，若 $`\alpha\lt \lVert X\rVert`$，則存在滿足 $`\lVert Y\rVert=\alpha`$ 的標準項 $`Y\lt X`$。

對從 $`X`$ 出發的展開使用良基歸納法證明 $`r(X)=\lVert X\rVert`$。

- 若 $`X=0`$，則兩邊都是 $`0`$。
- 設 $`X\ne 0`$。
  - 對所有 $`n`$ 都有 $`r(X[n])=\lVert X[n]\rVert\lt \lVert X\rVert`$。對後繼序數取上確界得 $`r(X)\leq\lVert X\rVert`$。
  - 對任意 $`\alpha\lt \lVert X\rVert`$，根據上述性質取 $`Y\lt X`$。由基本序列的共尾性知存在滿足 $`Y\leq X[n]`$ 的 $`n`$。因此 $`\alpha=\lVert Y\rVert\leq\lVert X[n]\rVert=r(X[n])\lt r(X)`$。這對所有 $`\alpha\lt \lVert X\rVert`$ 都成立，故 $`\lVert X\rVert\leq r(X)`$。

最後代入 $`X=E(M)`$ 並使用 $`F(E(M))=M`$。

## Lean 鏈接

- [矩陣展開約定的差異與秩](../../lean/Inverse.lean#L232)
- [用兩個不等式證明秩保持不變](../../lean/Inverse.lean#L579)
- [秩與序數值的一致性](../../lean/Inverse/Correspondence.lean#L115)
- [可數標準項的秩與序數值](https://github.com/koteitan/googology-lean/blob/main/Googology/Notation/ExBuchholz/RankVal.lean#L26)
