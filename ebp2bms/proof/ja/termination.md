[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/termination.md) | [Chinese (Traditional)](../zh-Hant/termination.md) | [English](../en/termination.md) | [Japanese](../ja/termination.md) | [Korean](../ko/termination.md)

# 標準トリオ数列の停止性

[主定理一覧](../../README-ja.md#主定理)

$`M_0\in\mathcal S`$ とする。各段で任意の自然数 $`n_i`$ を選んで $`M_{i+1}=M_i[n_i]`$ とし、空行列が現れたら停止する。
このとき、どのように $`n_i`$ を選んでも有限回で停止する。

## 証明

まず、展開先が端点 $`S`$ に戻らないことを確かめる。

- $`M=S`$ ならば、$`S[n]`$ の列数は $`1+3n`$ である。$`S`$ は $`5`$ 列であり、$`1+3n=5`$ を満たす自然数 $`n`$ は存在しない。
- $`M\in\mathcal M`$ かつ $`M\ne\varnothing`$ ならば、[下降性](complete.md)より $`M[n]`$ は評価を持つ。[端点には評価が存在しない](image.md)ので $`M[n]\ne S`$ である。

無限に展開が続くと仮定する。$`M_0=S`$ の場合でも $`M_1`$ 以降はすべて $`\mathcal M`$ に属し、一つも空行列ではない。よって、

```math
E(M_1)\gt E(M_2)\gt E(M_3)\gt \cdots
```

は可算標準項の無限降下列となる。標準項の順序の整礎性に反するので、展開は有限回で停止する。
空でない行列には必ず展開先があるから、停止時の行列は $`\varnothing`$ である。

### この論証で使った前提

[評価の下降性](complete.md)を導く段階で、三行行列の展開の既知の整礎性を帰納法に用いている。
従って、ここで示したのは下降性から停止性を導く含意と、その標準行列への適用である。
行列の整礎性を先に使わずに停止性を構成的に導く[当初の課題](../../../README-ja.md#停止性の構成的証明)は残っている。

## lean へのリンク

- [行列の整礎性の導入](../../lean/Inverse.lean#L211)
- [標準項の整礎性](../../../Ytosk/lean/Ytosk/WF.lean#L272)
- [評価の下降性](../../lean/Inverse/Correspondence.lean#L17)
- [端点を含む停止性への帰着](../../../Ytosk/lean/Ytosk/V3Top.lean#L611)
