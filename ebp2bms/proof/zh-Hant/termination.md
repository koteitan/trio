[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/termination.md) | [Chinese (Traditional)](../zh-Hant/termination.md) | [English](../en/termination.md) | [Japanese](../ja/termination.md) | [Korean](../ko/termination.md)

# 標準三元數列的終止性

[主定理一覽](../../README-zh-Hant.md#主定理)

設 $`M_0\in\mathcal S`$。每一步任取自然數 $`n_i`$，令 $`M_{i+1}=M_i[n_i]`$，出現空矩陣時停止。
無論如何選取 $`n_i`$，都將在有限步內停止。

## 證明

先驗證展開結果不會回到端點 $`S`$。

- 若 $`M=S`$，則 $`S[n]`$ 的列數為 $`1+3n`$。而 $`S`$ 有 $`5`$ 列，不存在滿足 $`1+3n=5`$ 的自然數 $`n`$。
- 若 $`M\in\mathcal M`$ 且 $`M\ne\varnothing`$，則由[下降性](complete.md)知 $`M[n]`$ 有求值結果。由於[端點無求值結果](image.md)，故 $`M[n]\ne S`$。

假設可無限展開。即使在 $`M_0=S`$ 的情形下，從 $`M_1`$ 起的所有矩陣也都屬於 $`\mathcal M`$，且均非空。因此，

```math
E(M_1)\gt E(M_2)\gt E(M_3)\gt \cdots
```

構成可數標準項的無窮嚴格下降序列。這與標準項的序的良基性矛盾，故展開必在有限步內停止。
非空矩陣必可展開，故停止時的矩陣為 $`\varnothing`$。

### 本論證所用的前提

在推導[求值的下降性](complete.md)時，歸納法使用了已知的三行矩陣展開的良基性。
因此，這裡證明的是從下降性推出終止性的蘊涵以及它在標準矩陣上的應用。
不預先使用矩陣的良基性而構造性地推出終止性，這一[最初的課題](../../../README-zh-Hant.md#終止性的構造性證明)仍未解決。

## Lean 鏈接

- [引入矩陣的良基性](../../lean/Inverse.lean#L211)
- [標準項的良基性](../../../Ytosk/lean/Ytosk/WF.lean#L272)
- [求值的下降性](../../lean/Inverse/Correspondence.lean#L17)
- [歸結為含端點的終止性](../../../Ytosk/lean/Ytosk/V3Top.lean#L611)
