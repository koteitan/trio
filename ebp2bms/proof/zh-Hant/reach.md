[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/reach.md) | [Chinese (Traditional)](../zh-Hant/reach.md) | [English](../en/reach.md) | [Japanese](../ja/reach.md) | [Korean](../ko/reach.md)

# 有限次展開的可達關係一致

[主定理一覽](../../README-zh-Hant.md#主定理)

設 $`X,Y\in\mathcal P`$，$`M,N\in\mathcal M`$。

```math
X\to^+Y\iff F(X)\to^+F(Y),\qquad
M\to^+N\iff E(M)\to^+E(N).
```

## 證明

### 項的可達關係

若 $`X\to^+Y`$，則每次展開都使項嚴格減小，故 $`Y\lt X`$。
反之，設 $`Y\lt X`$，對 $`X`$ 使用良基歸納法。由基本序列的共尾性，可取滿足 $`Y\leq X[n]`$ 的 $`n`$。

- 若 $`Y=X[n]`$，則 $`X\to Y`$。
- 若 $`Y\lt X[n]`$，由於 $`X[n]\lt X`$，由歸納假設得 $`X[n]\to^+Y`$。在路徑開頭加上 $`X\to X[n]`$。

故 $`X\to^+Y\iff Y\lt X`$。

### 矩陣的可達關係

若 $`M\to^+N`$，則由[下降性](complete.md)得 $`E(N)\lt E(M)`$。
反之，若 $`E(N)\lt E(M)`$，由[序的一致性](order.md)得 $`N\lt _{\mathrm{lex}}M`$，利用其證明中構造的路徑可得 $`M\to^+N`$。

### 兩種關係的比較

綜上可得 $`M\to^+N\iff E(N)\lt E(M)\iff E(M)\to^+E(N)`$。
令 $`M=F(X)`$，$`N=F(Y)`$，利用[往返等式](equivalence.md)即可推出另一條結論。
此論證不要求兩條路徑等長。

## Lean 鏈接

- [矩陣的可達關係](../../lean/Inverse.lean#L514)
- [項的可達關係](../../lean/Inverse.lean#L536)
- [從項到矩陣](../../lean/Inverse/Correspondence.lean#L81)
- [從矩陣到項](../../lean/Inverse/Correspondence.lean#L97)
