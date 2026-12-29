[← Back](../README.md) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 從擴展 Buchholz ψ 函數到三元數列系統終止性的翻譯映射

[課題與成果](../README-zh-Hant.md) · [轉換映射的定義沿革](history-zh-Hant.md) · [主定理](#主定理) · [對應表](sheet/0/README.md) · [計算實例](python/README-zh-Hant.md) · [參考文獻](#參考文獻)

我們以 [hemisemidemipresent/bms](https://github.com/hemisemidemipresent/bms) 中 `BMSMatrixAnalysis` 的方法 [`finalOrdinal(true)`](https://github.com/hemisemidemipresent/bms/blob/3a36161111bd835a7dcfbf8321826a79d939387c/src/lib/BMSMatrixAnalysis.js#L170-L179) 為基礎，定義了一個求值映射，把小於 SRO 的標準三元數列 $`M`$ 翻譯為擴展 Buchholz ψ 函數的可數標準項 $`E(M)`$。
本文將標準化改為[在每一步計算中進行](history-zh-Hant.md#標準化的時機)，並用 Lean 形式化證明瞭這一求值映射的正確性。
此外，我們定義了把可數標準項 $`X`$ 翻譯為標準三元數列 $`F(X)`$ 的逆映射，並證明瞭[二者互為逆映射](proof/zh-Hant/equivalence.md)。

下表給出一些例子。每列的三個分量按行號順序排列。

| $`X`$ | $`F(X)`$ |
|---|---|
| $`0`$ | $`\varnothing`$ |
| $`1`$ | $`(0,0,0)`$ |
| $`2`$ | $`(0,0,0)(0,0,0)`$ |
| $`\omega`$ | $`(0,0,0)(1,0,0)`$ |
| $`\varepsilon_0=\psi_0(\Omega_1)`$ | $`(0,0,0)(1,1,0)`$ |
| $`\psi_0(\Omega_\omega)`$ | $`(0,0,0)(1,1,1)`$ |

每次展開都會使 $`E(M)`$ 嚴格減小。此外，從 $`F(X)`$ 開始展開所確定的秩恰好是 $`X`$ 所表示的序數。

## 擴展 Buchholz ψ 函數對應的序數記號的定義

用 $`\mathrm{Ord}`$ 表示所有序數構成的類，$`T`$ 表示所有項，所有小於 $`\Omega_1`$ 的標準項組成 $`\mathcal P`$。

```math
\begin{array}{lrcl}
\text{坍縮函數} & \psi\colon \mathrm{Ord}\times\mathrm{Ord} & \to & \mathrm{Ord} \cr
 & (v,\alpha) & \mapsto & \psi_v(\alpha) \cr
 & & & \cr
\text{序數賦值} & \lVert\,\cdot\,\rVert\colon T & \to & \mathrm{Ord} \cr
 & X & \mapsto & \lVert X\rVert \cr
 & & & \cr
\text{基本序列的定義域} & \mathrm{dom}\colon T & \to & T \cr
 & X & \mapsto & \mathrm{dom}(X) \cr
 & & & \cr
\text{基本序列} & [\,]\colon T\times T & \to & T \cr
 & (X,Y) & \mapsto & X[Y] \cr
 & & & \cr
\text{按自然數展開} & [\,]\colon (\mathcal P\setminus\{0\})\times\mathbb N & \to & \mathcal P \cr
 & (X,n) & \mapsto & X[n]
\end{array}
```

[坍縮函數、項、序、標準形及基本序列的定義](proof/zh-Hant/psi.md)

## 三元數列系統的定義

用 $`\mathcal T`$ 表示所有三元數列。求父列時固定一個有 $`\ell`$ 列的矩陣 $`M`$，列號集合記為 $`I_M=\{i\in\mathbb N\mid i\lt \ell\}`$。
無父列記為 $`\bot`$。展開時複製次數 $`n`$ 允許取 $`0`$。

```math
\begin{array}{lrcl}
\text{父列} & P_M\colon \{0,1,2\}\times I_M & \to & I_M\cup\{\bot\} \cr
 & (r,i) & \mapsto & P_r(i) \cr
 & & & \cr
\text{展開} & [\,]\colon (\mathcal T\setminus\{\varnothing\})\times\mathbb N & \to & \mathcal T \cr
 & (M,n) & \mapsto & M[n]
\end{array}
```

[父列、祖先列、展開及標準三元數列的定義](proof/zh-Hant/tss.md)

## 翻譯映射的定義

從[標準三元數列](proof/zh-Hant/tss.md#標準三元數列)的集合 $`\mathcal S`$ 中去掉端點 $`S`$ 後，所得集合記為 $`\mathcal M=\mathcal S\setminus\{S\}`$。
翻譯記為 $`F`$，求值記為 $`E`$。

```math
\begin{array}{lrcl}
\text{翻譯映射} & F\colon \mathcal P & \to & \mathcal M \cr
 & X & \mapsto & F(X) \cr
 & & & \cr
\text{求值映射} & E\colon \mathcal M & \to & \mathcal P \cr
 & M & \mapsto & E(M)
\end{array}
```

[翻譯映射和求值的定義](proof/zh-Hant/translation.md)

### 研究沿革

2020年，Ytosk 在 Fandom 的文章中提出了從小於 SRO 的標準三元數列求出擴展 Buchholz $`\psi`$ 項的方法。
2024年，Ytosk 在 Miro 的「BMS analysis」白板（未公開）上進一步完善了定義，用流程圖描述了遞歸求各列下標和值的步驟。
2026年，hemisemidemipresent 發佈了可視化各列下標和值的計算過程的 JavaScript 版本。

本研究以 JavaScript 版為基礎，定義了在每一步計算中將項標準化的求值映射 $`E`$。
進一步地，給定項 $`X`$，我們構造了搜索滿足 $`E(M)=X`$ 的矩陣 $`M`$ 的翻譯映射 $`F`$，並證明瞭二者互為逆映射。

[轉換映射的定義沿革與各資料的比較](history-zh-Hant.md)

## 證明

一次展開記為 $`\to`$，至少一次的有限次展開記為 $`\to^+`$，允許零次的有限次展開記為 $`\to^*`$。
以下設 $`X,Y\in\mathcal P`$，$`M,N\in\mathcal M`$。

### 主定理

| 定理及證明 | 命題 |
|---|---|
| [求值的下降性與共尾性](proof/zh-Hant/complete.md) | 若 $`M\ne\varnothing`$，則 $`E(M[n])\lt E(M)`$。對任意 $`X\lt E(M)`$，存在 $`n`$ 使得 $`X\leq E(M[n])`$。 |
| [搜索的終止性與正確性](proof/zh-Hant/graph.md) | 可在有限步內求出 $`F(X)`$，且 $`F(X)=M\iff E(M)=X`$。 |
| [雙射](proof/zh-Hant/equivalence.md) | $`E(F(X))=X`$ 且 $`F(E(M))=M`$。 |
| [像的刻畫](proof/zh-Hant/image.md) | 在全體三行矩陣中有 $`F(\mathcal P)=\mathcal S\setminus\{S\}`$。 |
| [序的一致性](proof/zh-Hant/order.md) | $`X\lt Y\iff F(X)\lt _{\mathrm{lex}}F(Y)`$。 |
| [有限次展開的可達關係](proof/zh-Hant/reach.md) | $`X\to^+Y\iff F(X)\to^+F(Y)`$。 |
| [雙向共尾性](proof/zh-Hant/cofinal.md) | 若 $`F(X)\to N`$，則存在 $`Y`$ 使得 $`X\to Y`$ 且 $`F(Y)\to^*N`$。反向也成立。 |
| [秩的一致性](proof/zh-Hant/rank.md) | $`\mathrm{rk}(F(X))=\mathrm{rk}(X)=\lVert X\rVert`$。 |
| [單步保持性與可交換性的反例](proof/zh-Hant/not_one_step.md) | 在兩個方向上，一步都不一定映為一步。 |
| [標準三元數列的終止性](proof/zh-Hant/termination.md) | 即使從 $`S`$ 開始，也不可能無限展開。 |

最後一項終止性證明使用了已知的良基性。[構造性證明這一課題](../README-zh-Hant.md#終止性的構造性證明)仍未完成。

## lean

### 公理與前提

主定理依賴三條公理，即 `propext`、`Classical.choice`、`Quot.sound`。
我們用到 [googology-lean](https://github.com/koteitan/googology-lean) 中證明的三行矩陣和可數標準項的良基性、基本序列的共尾性以及項的秩與其序數值的一致性。
[求值的下降性與共尾性](lean/Inverse/Correspondence.lean#L14-L18)已經證明，無需額外假設。

證明的對象是[每一步都進行標準化的求值關係](../Ytosk/lean/Ytosk/Val.lean#L37-L70)。
證明範圍未涵蓋與 [ytosk 原文](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO)中最小性條件的等價性，也未涵蓋整個 Python 程序的正確性。

### Lean 代碼

[Lean 代碼及定理一覽](lean/README-zh-Hant.md)

### 構建方法

使用 Lean 自帶的 Lake。[lean-toolchain](lean/lean-toolchain) 指定的 Lean 版本為 `v4.30.0`。

根據[依賴配置](lean/lakefile.toml)，將 [googology-lean](https://github.com/koteitan/googology-lean) 放在與 `trio/` 相同的父目錄中，並命名為 `googology-lean-main/`。
如尚未下載，請在 `trio/` 中執行以下命令。

```sh
git clone https://github.com/koteitan/googology-lean.git ../googology-lean-main
```

在 `trio/` 中執行以下步驟，構建[主定理](lean/Inverse/Correspondence.lean)及其依賴項。

```sh
cd ebp2bms/lean
lake build Inverse.Correspondence
```

如需構建整個庫，請在同一 `ebp2bms/lean/` 目錄中執行 `lake build`。

## Python 代碼

[Python 版使用方法](python/README-zh-Hant.md)

## 參考文獻

### 定義和翻譯映射的出處

| 作者與資料 | 本文參考的內容 |
|---|---|
| Googology Wiki, [Extended Buchholz's function](https://googology.miraheze.org/wiki/Extended_Buchholz%27s_function) | Denis Maksudov 的擴展。閉包 $`C_v(\alpha)`$ 與坍縮函數 $`\psi_v(\alpha)`$ 的定義。 |
| P進大好きbot《[擴展 Buchholz OCF 對應的序數記號](https://googology.fandom.com/ja/wiki/ユーザーブログ:P進大好きbot/拡張Buchholz_OCFに伴う順序数表記)》，巨大數研究 Wiki，2018年6月9日 | 項及其序、序數賦值、標準形、$`\mathrm{dom}(X)`$ 及基本序列 $`X[Y]`$。 |
| BashicuHyudora《[用 BASIC 語言整理巨大數](https://googology.fandom.com/ja/wiki/ユーザーブログ:BashicuHyudora/BASIC言語による巨大数のまとめ?oldid=15603)》，巨大數研究 Wiki | Bashicu 矩陣系統展開規則 BM4 的原始出處。 |
| Koteitan《[Bashicu 矩陣的數學定義](https://googology.fandom.com/ja/wiki/ユーザーブログ:Koteitan/バシク行列の数式的定義)》，巨大數研究 Wiki，2018年9月22日 | 父列、複製區間、上升量和上升矩陣。本文在三元數列的展開中採用了三行的情形。 |
| Ytosk, [Algorithm that changes BMS matrices into ordinals up to SRO](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO), Googology Wiki, 2020年9月6日 | 端點 $`S`$ 及根據各列的下標和值對矩陣求值的方法。 |
| Ytosk, Miro「BMS analysis」白板上的流程圖（未公開），2024年6月3日 | 遞歸求各列的升級目標、下標和值的步驟。 |
| [hemisemidemipresent/bms](https://github.com/hemisemidemipresent/bms)，[2026年5月19日版](https://github.com/hemisemidemipresent/bms/tree/3a36161111bd835a7dcfbf8321826a79d939387c) | 求值映射 $`E`$ 所依據的 JavaScript 實現。`finalOrdinal(true)` 依次累加各零列的值，最後對和進行標準化。 |

### 證明所參考的論文與講義

- W. Buchholz, [A new system of proof-theoretic ordinal functions](https://epub.ub.uni-muenchen.de/3841/), *Annals of Pure and Applied Logic* **32** (1986), 195–207. 證明基本序列的各展開結果為標準項時用到了第3節的引理3.2–3.6。擴展版還考察下標本身的分量。
- T. Arai, [Wellfoundedness proof with the maximal distinguished set](https://arxiv.org/abs/2211.08619), 2022. 參考了利用最大區別集證明標準項良基性的方法。
- T. Arai, [Lectures on Ordinal Analysis](https://arxiv.org/abs/2304.00246), 2023. 將第3節的閉包和歸納法應用於擴展 Buchholz 項。[良基性證明](../Ytosk/wf.md)中列出了引理的對應關係。
- T. J. Carlson, [Elementary patterns of resemblance](https://www.sciencedirect.com/science/article/pii/S0168007200000403), *Annals of Pure and Applied Logic* **108** (2001), 19–77. 本文所用的矩陣良基性證明中，賦予各列的序數之間的關係以此為基礎。

### 使用的形式化成果與實現

- [koteitan/bms-elem-pattern](https://github.com/koteitan/bms-elem-pattern) 用 Carlson 的初等子結構關係證明瞭 Bashicu 矩陣系統的終止性。另見[三行情形的說明](https://github.com/koteitan/bms-elem-pattern/blob/main/proof/tss/README.md)。
- 來自 [koteitan/googology-lean](https://github.com/koteitan/googology-lean) 的結果包括[可數標準項的基本序列、共尾性與秩](https://github.com/koteitan/googology-lean/blob/main/Googology/Notation/ExBuchholz/README-ja.md)，以及[將上述終止性證明推廣到任意矩陣的結果](https://github.com/koteitan/googology-lean/blob/main/Googology/Notation/BMS/Any.lean)。
- [hemisemidemipresent/bms](https://github.com/hemisemidemipresent/bms) 是用遞歸式計算 Ytosk 的求值函數時所參考的 JavaScript 實現。
