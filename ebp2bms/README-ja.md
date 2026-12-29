[← Back](../README.md) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 拡張ブーフホルツのψからトリオ数列システムの停止性への翻訳写像

[課題と成果](../README-ja.md) ・ [変換写像の定義の変遷](history-ja.md) ・ [主定理](#主定理) ・ [対応表](sheet/0/README.md) ・ [計算例](python/README-ja.md) ・ [参考文献](#参考文献)

[hemisemidemipresent/bms](https://github.com/hemisemidemipresent/bms) の `BMSMatrixAnalysis` のメソッド [`finalOrdinal(true)`](https://github.com/hemisemidemipresent/bms/blob/3a36161111bd835a7dcfbf8321826a79d939387c/src/lib/BMSMatrixAnalysis.js#L170-L179) をもとに、SRO 未満の標準トリオ数列 $`M`$ を拡張ブーフホルツの ψ の可算な標準項 $`E(M)`$ に翻訳する評価写像を定めた。
本稿では[計算の各段で標準化する](history-ja.md#標準化の時点)ように変更し、この評価写像の妥当性を Lean で形式証明した。
また、可算な標準項 $`X`$ を標準トリオ数列 $`F(X)`$ に翻訳する逆写像を定義し、[両者が互いに逆写像であること](proof/ja/equivalence.md)を証明した。

例えば、次のように対応する。各列の三つの成分は行番号の順に書いた。

| $`X`$ | $`F(X)`$ |
|---|---|
| $`0`$ | $`\varnothing`$ |
| $`1`$ | $`(0,0,0)`$ |
| $`2`$ | $`(0,0,0)(0,0,0)`$ |
| $`\omega`$ | $`(0,0,0)(1,0,0)`$ |
| $`\varepsilon_0=\psi_0(\Omega_1)`$ | $`(0,0,0)(1,1,0)`$ |
| $`\psi_0(\Omega_\omega)`$ | $`(0,0,0)(1,1,1)`$ |

展開のたびに $`E(M)`$ は真に小さくなる。さらに、$`F(X)`$ からの展開で定まる階数は $`X`$ が表す順序数そのものになる。

## 拡張ブーフホルツのψに伴う順序数表記の定義

順序数全体のクラスを $`\mathrm{Ord}`$、項全体を $`T`$、$`\Omega_1`$ 未満の標準項全体を $`\mathcal P`$ とする。

```math
\begin{array}{lrcl}
\text{崩壊関数} & \psi\colon \mathrm{Ord}\times\mathrm{Ord} & \to & \mathrm{Ord} \cr
 & (v,\alpha) & \mapsto & \psi_v(\alpha) \cr
 & & & \cr
\text{順序数への評価} & \lVert\,\cdot\,\rVert\colon T & \to & \mathrm{Ord} \cr
 & X & \mapsto & \lVert X\rVert \cr
 & & & \cr
\text{基本列の定義域} & \mathrm{dom}\colon T & \to & T \cr
 & X & \mapsto & \mathrm{dom}(X) \cr
 & & & \cr
\text{基本列} & [\,]\colon T\times T & \to & T \cr
 & (X,Y) & \mapsto & X[Y] \cr
 & & & \cr
\text{自然数による展開} & [\,]\colon (\mathcal P\setminus\{0\})\times\mathbb N & \to & \mathcal P \cr
 & (X,n) & \mapsto & X[n]
\end{array}
```

[崩壊関数・項・順序・標準形・基本列の定義](proof/ja/psi.md)

## トリオ数列システムの定義

トリオ数列全体を $`\mathcal T`$ とする。親を求めるときは $`\ell`$ 列の行列 $`M`$ を固定し、列番号の集合を $`I_M=\{i\in\mathbb N\mid i\lt \ell\}`$ とする。
親がないことを $`\bot`$ で表す。展開のコピー数 $`n`$ には $`0`$ も許す。

```math
\begin{array}{lrcl}
\text{親} & P_M\colon \{0,1,2\}\times I_M & \to & I_M\cup\{\bot\} \cr
 & (r,i) & \mapsto & P_r(i) \cr
 & & & \cr
\text{展開} & [\,]\colon (\mathcal T\setminus\{\varnothing\})\times\mathbb N & \to & \mathcal T \cr
 & (M,n) & \mapsto & M[n]
\end{array}
```

[親・祖先・展開・標準トリオ数列の定義](proof/ja/tss.md)

## 翻訳写像の定義

[標準トリオ数列](proof/ja/tss.md#標準トリオ数列)の集合 $`\mathcal S`$ から端点 $`S`$ を除いた集合を $`\mathcal M=\mathcal S\setminus\{S\}`$ とする。
翻訳を $`F`$、評価を $`E`$ と書く。

```math
\begin{array}{lrcl}
\text{翻訳写像} & F\colon \mathcal P & \to & \mathcal M \cr
 & X & \mapsto & F(X) \cr
 & & & \cr
\text{評価写像} & E\colon \mathcal M & \to & \mathcal P \cr
 & M & \mapsto & E(M)
\end{array}
```

[翻訳写像と評価の定義](proof/ja/translation.md)

### 今までの経緯

2020年、Ytosk 氏は Fandom の記事で、SRO 未満の標準トリオ数列から拡張ブーフホルツの $`\psi`$ 項を求める方法を提案した。
2024年、Ytosk 氏は Miro の「BMS analysis」ボード（非公開）で定義をさらに進め、各列の添字と値を再帰的に求める手順をフローチャートにまとめた。
2026年、hemisemidemipresent 氏は各列の添字と値の計算過程を可視化する JavaScript 版を公開した。

本研究では JavaScript 版をもとに、計算の各段で項を標準化する評価写像 $`E`$ を定めた。
さらに、与えられた項 $`X`$ に対して $`E(M)=X`$ となる行列 $`M`$ を探す翻訳写像 $`F`$ を構成し、両者が互いに逆写像であることを証明した。

[変換写像の定義の変遷と各資料の比較](history-ja.md)

## 証明

一回の展開を $`\to`$、一回以上の有限回の展開を $`\to^+`$、零回以上の有限回の展開を $`\to^*`$ と書く。
以下では $`X,Y\in\mathcal P`$、$`M,N\in\mathcal M`$ とする。

### 主定理

| 定理と証明 | 主張 |
|---|---|
| [評価の下降性と共終性](proof/ja/complete.md) | $`M\ne\varnothing`$ ならば $`E(M[n])\lt E(M)`$。任意の $`X\lt E(M)`$ に対して、ある $`n`$ で $`X\leq E(M[n])`$。 |
| [探索の停止性と正しさ](proof/ja/graph.md) | $`F(X)`$ は有限回で求まり、$`F(X)=M\iff E(M)=X`$。 |
| [全単射](proof/ja/equivalence.md) | $`E(F(X))=X`$ かつ $`F(E(M))=M`$。 |
| [像の特徴付け](proof/ja/image.md) | 三行行列全体の中で $`F(\mathcal P)=\mathcal S\setminus\{S\}`$。 |
| [順序の一致](proof/ja/order.md) | $`X\lt Y\iff F(X)\lt _{\mathrm{lex}}F(Y)`$。 |
| [有限回の展開による到達関係](proof/ja/reach.md) | $`X\to^+Y\iff F(X)\to^+F(Y)`$。 |
| [双方向の共終性](proof/ja/cofinal.md) | $`F(X)\to N`$ ならば、ある $`Y`$ で $`X\to Y`$ かつ $`F(Y)\to^*N`$。逆方向も成立する。 |
| [階数の一致](proof/ja/rank.md) | $`\mathrm{rk}(F(X))=\mathrm{rk}(X)=\lVert X\rVert`$。 |
| [一手の保存と可換性への反例](proof/ja/not_one_step.md) | 両方向とも、一手が常に一手に移るとは限らない。 |
| [標準トリオ数列の停止性](proof/ja/termination.md) | $`S`$ から始めても、無限に展開を続けることはできない。 |

最後の停止性は、すでに知られている整礎性を使う。[構成的証明の課題](../README-ja.md#停止性の構成的証明)は引き続き未完成である。

## lean

### 公理と前提

主定理の依存公理は `propext`、`Classical.choice`、`Quot.sound` の三つ。
[googology-lean](https://github.com/koteitan/googology-lean) で証明された三行行列と可算標準項の整礎性、基本列の共終性、項の階数と順序数値の一致を利用する。
[評価の下降性と共終性](lean/Inverse/Correspondence.lean#L14-L18) は証明済みで、追加の仮定は要らない。

証明対象は [各段で標準化する評価関係](../Ytosk/lean/Ytosk/Val.lean#L37-L70) である。
[ytosk 氏の原記事](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO) の最小性条件との同値性、および Python 版のプログラム全体の正しさは証明範囲に含まれない。

### lean コード

[Lean のコードと定理の一覧](lean/README-ja.md)

### ビルド方法

Lean に付属する Lake を使う。[lean-toolchain](lean/lean-toolchain) で指定した Lean のバージョンは `v4.30.0`。

[依存先の設定](lean/lakefile.toml) に合わせて、[googology-lean](https://github.com/koteitan/googology-lean) を `trio/` と同じ親ディレクトリに `googology-lean-main/` という名前で置く。
まだ取得していない場合は、`trio/` で次を実行する。

```sh
git clone https://github.com/koteitan/googology-lean.git ../googology-lean-main
```

`trio/` から次の手順で[主定理](lean/Inverse/Correspondence.lean)とその依存先をビルドする。

```sh
cd ebp2bms/lean
lake build Inverse.Correspondence
```

ライブラリ全体をビルドする場合は、同じ `ebp2bms/lean/` で `lake build` を実行する。

## python コード

[Python 版の使い方](python/README-ja.md)

## 参考文献

### 定義と翻訳写像の出典

| 著者・資料 | 本稿で参照した内容 |
|---|---|
| Googology Wiki, [Extended Buchholz's function](https://googology.miraheze.org/wiki/Extended_Buchholz%27s_function) | Denis Maksudov 氏による拡張。閉包 $`C_v(\alpha)`$ と崩壊関数 $`\psi_v(\alpha)`$ の定義。 |
| P進大好きbot「[拡張Buchholz OCFに伴う順序数表記](https://googology.fandom.com/ja/wiki/ユーザーブログ:P進大好きbot/拡張Buchholz_OCFに伴う順序数表記)」巨大数研究 Wiki、2018年6月9日 | 項とその順序、順序数への評価、標準形、$`\mathrm{dom}(X)`$ と基本列 $`X[Y]`$。 |
| BashicuHyudora「[BASIC言語による巨大数のまとめ](https://googology.fandom.com/ja/wiki/ユーザーブログ:BashicuHyudora/BASIC言語による巨大数のまとめ?oldid=15603)」巨大数研究 Wiki | バシク行列システムの展開規則 BM4 の原典。 |
| Koteitan「[バシク行列の数式的定義](https://googology.fandom.com/ja/wiki/ユーザーブログ:Koteitan/バシク行列の数式的定義)」巨大数研究 Wiki、2018年9月22日 | 親、コピーする区間、上昇量、上昇行列。三行の場合を本稿のトリオ数列の展開に用いた。 |
| Ytosk, [Algorithm that changes BMS matrices into ordinals up to SRO](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO), Googology Wiki, 2020年9月6日 | 端点 $`S`$ と、各列の添字・値から行列を評価する方法。 |
| Ytosk, Miro「BMS analysis」ボードのフローチャート（非公開）、2024年6月3日 | 各列のアップグレード先、添字、値を再帰的に求める手順。 |
| [hemisemidemipresent/bms](https://github.com/hemisemidemipresent/bms)、[2026年5月19日版](https://github.com/hemisemidemipresent/bms/tree/3a36161111bd835a7dcfbf8321826a79d939387c) | 評価写像 $`E`$ のもとにした JavaScript 実装。`finalOrdinal(true)` は零列の値を順に足し、最後に和を標準化する。 |

### 証明で参照した論文・講義録

- W. Buchholz, [A new system of proof-theoretic ordinal functions](https://epub.ub.uni-muenchen.de/3841/), *Annals of Pure and Applied Logic* **32** (1986), 195–207. 第3節の補題3.2–3.6を、基本列の展開先が標準項になることの証明に用いた。拡張版では添字自身の成分も調べる。
- T. Arai, [Wellfoundedness proof with the maximal distinguished set](https://arxiv.org/abs/2211.08619), 2022. 最大の区別された集合を使って標準項の整礎性を示す方法を参照した。
- T. Arai, [Lectures on Ordinal Analysis](https://arxiv.org/abs/2304.00246), 2023. 第3節の閉包と帰納法を拡張ブーフホルツの項に適用した。[整礎性の証明](../Ytosk/wf.md)に補題の対応を記した。
- T. J. Carlson, [Elementary patterns of resemblance](https://www.sciencedirect.com/science/article/pii/S0168007200000403), *Annals of Pure and Applied Logic* **108** (2001), 19–77. 本稿で利用する行列の整礎性の証明で、列に付ける順序数の関係の基になった。

### 利用した形式化と実装

- [koteitan/bms-elem-pattern](https://github.com/koteitan/bms-elem-pattern) は、Carlson の初等部分構造の関係を用いたバシク行列システムの停止性証明である。[三行の場合の解説](https://github.com/koteitan/bms-elem-pattern/blob/main/proof/tss/README.md)も参照。
- [koteitan/googology-lean](https://github.com/koteitan/googology-lean) から、[可算標準項の基本列・共終性・階数](https://github.com/koteitan/googology-lean/blob/main/Googology/Notation/ExBuchholz/README-ja.md)と、上の停止性証明を[任意の行列へ拡張した結果](https://github.com/koteitan/googology-lean/blob/main/Googology/Notation/BMS/Any.lean)を利用した。
- [hemisemidemipresent/bms](https://github.com/hemisemidemipresent/bms) は、Ytosk 氏の評価を再帰式で計算する際に参照した JavaScript 実装である。
