[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/cofinal.md) | [Chinese (Traditional)](../zh-Hant/cofinal.md) | [English](../en/cofinal.md) | [Japanese](../ja/cofinal.md) | [Korean](../ko/cofinal.md)

# 雙向共尾性

[主定理一覽](../../README-zh-Hant.md#主定理)

設 $`X,Y\in\mathcal P`$，$`M,N\in\mathcal M`$。下列兩條成立。

- 若 $`F(X)\to N`$，則存在 $`Y`$ 使得 $`X\to Y`$ 且 $`F(Y)\to^*N`$。
- 若 $`E(M)\to Y`$，則存在 $`N`$ 使得 $`M\to N`$ 且 $`E(N)\to^*Y`$。

換言之，對於先翻譯再走一步所到達的點，也可以在原系統中先走一步再翻譯，然後再走有限步到達該點。

## 證明

### 從項到矩陣

設 $`F(X)\to N`$。令 $`Z=E(N)`$。由[雙射](equivalence.md)和[下降性](complete.md)可得

```math
F(Z)=N,\qquad Z\lt E(F(X))=X.
```

由基本序列的共尾性，為使 $`Z\leq X[n]`$ 成立可選取相應的 $`n`$。令 $`Y=X[n]`$，則 $`X\to Y`$。

- 若 $`Z=Y`$，則 $`F(Y)=N`$，零步即可到達。
- 若 $`Z\lt Y`$，則由[可達關係的一致性](reach.md)得 $`F(Y)\to^+F(Z)=N`$。

### 從矩陣到項

設 $`E(M)\to Y`$。由[可達關係的一致性](reach.md)及 $`F(E(M))=M`$ 得 $`M\to^+F(Y)`$。
路徑長度為正，故可分離出第一步。

```math
M\to N\to^*F(Y).
```

- 若 $`N=F(Y)`$，則 $`E(N)=Y`$。
- 若 $`N\to^+F(Y)`$，再用可達關係的一致性得 $`E(N)\to^+E(F(Y))=Y`$。

兩種情形下都有 $`E(N)\to^*Y`$。

## Lean 鏈接

- [從項的基本序列選取展開結果的引理](../../lean/Inverse.lean#L562)
- [雙向共尾性](../../lean/Inverse/Correspondence.lean#L101)
