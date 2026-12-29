[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/order.md) | [Chinese (Traditional)](../zh-Hant/order.md) | [English](../en/order.md) | [Japanese](../ja/order.md) | [Korean](../ko/order.md)

# 序的一致性

[主定理一覽](../../README-zh-Hant.md#主定理)

對 $`M,N\in\mathcal M`$ 以及 $`X,Y\in\mathcal P`$ 有

```math
M\lt _{\mathrm{lex}}N\iff E(M)\lt E(N),\qquad
X\lt Y\iff F(X)\lt _{\mathrm{lex}}F(Y).
```

## 證明

### 字典序較小的矩陣可達

設 $`M\lt _{\mathrm{lex}}N`$。對從 $`N`$ 出發的展開使用良基歸納法。

- 若 $`M=\varnothing`$，則 $`N\ne\varnothing`$。用複製次數為 $`1`$ 的展開逐列刪除末列，有限步即可到達 $`M`$。
- 若 $`M\ne\varnothing`$，由三元數列相對於字典序的共尾性，存在滿足 $`M\leq_{\mathrm{lex}}N[n]`$ 的 $`n`$。
  - 若 $`M=N[n]`$，則一步可達。
  - 若 $`M\lt _{\mathrm{lex}}N[n]`$，則由歸納假設得 $`N[n]\to^+M`$。在路徑開頭加上 $`N\to N[n]`$ 即可。

這裡所用的共尾性是按字典序比較列的性質，無需假設 $`E`$ 的單調性。

### 求值保持序

對所得路徑 $`N\to^+M`$ 的每一步應用[下降性](complete.md)，即得 $`E(M)\lt E(N)`$。
反之，設 $`E(M)\lt E(N)`$。若 $`M=N`$ 則兩值相等，若 $`N\lt _{\mathrm{lex}}M`$ 則由上述結果得 $`E(N)\lt E(M)`$。兩者均矛盾，故由字典序的三歧性有 $`M\lt _{\mathrm{lex}}N`$。

特別地，若 $`E(M)=E(N)`$ 則 $`M=N`$。得出這一唯一性時未用到 $`F`$。
最後，由[搜索的正確性](graph.md)代入 $`E(F(X))=X`$ 和 $`E(F(Y))=Y`$，即得從項到矩陣的命題。

## Lean 鏈接

- [從字典序構造展開路徑](../../../Ytosk/lean/Ytosk/V3Order.lean#L155)
- [求值的嚴格單調性與唯一性](../../lean/Inverse.lean#L308)
- [翻譯與字典序](../../lean/Inverse/Correspondence.lean#L85)
