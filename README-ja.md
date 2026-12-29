[← Back](./) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# トリオ数列システムの停止性の構成的証明（未完成）

## 課題と成果

| 課題 | 状態 |
|---|---|
| [トリオ数列システムの停止性の構成的証明](#停止性の構成的証明) | 未完成 |
| [拡張ブーフホルツのψからトリオ数列システムへの翻訳写像](ebp2bms/README-ja.md) | 形式証明済み |

翻訳写像の対象は、可算標準 ψ 項と SRO 未満の標準トリオ数列である。
[主定理と証明](ebp2bms/README-ja.md#主定理)では、双方向の変換と階数の一致を扱う。
[Python 版](ebp2bms/python/README-ja.md)で具体例を計算できる。

<a id="停止性の構成的証明"></a>

## 停止性の構成的証明（未完成）

[Lean のコード](lean/) ・ [証明の組み立て](lean/Final.lean) ・ [研究記録](STATUS.md)

[ペア数列の停止性の証明](https://github.com/koteitan/yet-another-pss-proof)に続き、
三行バシク行列の展開が必ず停止することを、構文に基づいて証明するのが目標である。
まず、第 $`3`$ 成分 $`z`$ が $`z\lt 2`$ を満たす範囲を扱う。

生成元は第 $`3`$ 成分を $`1`$ で打ち切った対角列である。$`v\geq 1`$ に対し、

```math
(0,0,0)(1,1,1)(2,2,2)[v]
=(0,0,0)(1,1,1)\cdots(v,v,1).
```

ここでは $`v`$ をコピー数とする。この断片は BM4-Analysis の $`\psi(K)`$（弱コンパクト）までの主脈を含む。
展開規則は Koteitan 氏の「[バシク行列の数式的定義](https://googology.fandom.com/ja/wiki/ユーザーブログ:Koteitan/バシク行列の数式的定義)」の BM4 の節に従う。上昇行列 $`A_{xy}`$ もそこで定義されている。

- [lean/](lean/) に停止性の構成的証明のための形式化を置く。
- [tools/](tools/) に BM4 の実行モデルと検証用のプログラムを置く。

## 資料

- [bms2dbms/tools/README.md](bms2dbms/tools/README.md) — CLI `bms2dbms` / `dbms2yseq` / `bms2yseq`
  （BMS 2 行標準形 <-> DBMS 標準形 <-> Y 数列）の使い方（[English](bms2dbms/tools/README-en.md)）、
  [algorithm.md](bms2dbms/tools/algorithm.md) — 変換アルゴリズムと証明されていること
  （[English](bms2dbms/tools/algorithm-en.md)）
- [dom.md](dom.md) — 拡張ブーフホルツ OCF の `dom` 関数と BM4 展開分岐の対応
- `tools/normalize_sheet.py` — BM4-Analysis シートのラベルを形式だけ正規化して
  `tmp/fixed-sheet/`（バージョン管理外）と `tools/omega_alpha_rows.tsv` を作る
- 拡張ブーフホルツ $`\psi`$ ↔ **DBMS 3 行**
  — $`\alpha\lt \varepsilon_0`$ [対応表1](ebp2dbms/sheet/1/README.md) / $`\varepsilon_0\leq\alpha`$ [対応表2](ebp2dbms/sheet/2/README.md)
  （[English](ebp2dbms/sheet/1/README-en.md)）。変換関数は
  [MrredsharkFan 氏の `bmsToDbms`](https://github.com/MrredsharkFan/w-Y-global-lngi)
- 拡張ブーフホルツ $`\psi`$ ↔ トリオ数列
  — 対応表
  $`M\leq\psi_0(\Omega_\omega)`$ [対応表0](ebp2bms/sheet/0/README.md) /
  $`\psi_0(\Omega_\omega)\leq M\lt \psi_0(\Omega_{\varepsilon_0})`$ [対応表1](ebp2bms/sheet/1/README.md) /
  $`\psi_0(\Omega_{\varepsilon_0})\leq M\leq\psi_0(\Omega_\Lambda)`$ [対応表2](ebp2bms/sheet/2/README.md)、
  $`\alpha\lt \varepsilon_0`$ [アルゴリズム1](ebp2bms/algorithm/1/README.md) / $`\varepsilon_0\leq\alpha\lt \Lambda`$ [アルゴリズム2](ebp2bms/algorithm/2/README.md)
  （[English](ebp2bms/sheet/0/README-en.md)）
