[← Back](./) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 三元数列系统终止性的构造性证明（未完成）

## 课题与成果

| 课题 | 状态 |
|---|---|
| [三元数列系统终止性的构造性证明](#终止性的构造性证明) | 未完成 |
| [从扩展 Buchholz ψ 函数到三元数列系统的翻译映射](ebp2bms/README-zh-Hans.md) | 已形式化证明 |

翻译映射联系可数标准 ψ 项与小于 SRO 的标准三元数列。
[主定理及证明](ebp2bms/README-zh-Hans.md#主定理)讨论双向转换及秩的一致性。
可用 [Python 版](ebp2bms/python/README-zh-Hans.md)计算具体实例。

<a id="终止性的构造性证明"></a>

## 终止性的构造性证明（未完成）

[Lean 代码](lean/) · [证明结构](lean/Final.lean) · [研究记录](STATUS.md)

继[二元数列终止性的证明](https://github.com/koteitan/yet-another-pss-proof)之后，
我们的目标是从语法出发，证明三行 Bashicu 矩阵的展开必然终止。
首先考虑第 $`3`$ 个分量 $`z`$ 满足 $`z\lt 2`$ 的范围。

生成元是把第 $`3`$ 个分量截断在 $`1`$ 的对角序列。对 $`v\geq 1`$ 有

```math
(0,0,0)(1,1,1)(2,2,2)[v]
=(0,0,0)(1,1,1)\cdots(v,v,1).
```

这里 $`v`$ 是复制次数。这一片段包含 BM4-Analysis 中直至 $`\psi(K)`$（弱紧致）的主干。
展开规则遵循 Koteitan 的《[Bashicu 矩阵的数学定义](https://googology.fandom.com/ja/wiki/ユーザーブログ:Koteitan/バシク行列の数式的定義)》中的 BM4 一节。该节也定义了上升矩阵 $`A_{xy}`$。

- [lean/](lean/) 存放终止性构造性证明的形式化代码。
- [tools/](tools/) 存放 BM4 的可执行模型及验证程序。

## 资料

- [bms2dbms/tools/README.md](bms2dbms/tools/README.md) — CLI `bms2dbms` / `dbms2yseq` / `bms2yseq`
  （两行 BMS 标准形 <-> DBMS 标准形 <-> Y 数列）的使用方法（[English](bms2dbms/tools/README-en.md)），
  [algorithm.md](bms2dbms/tools/algorithm.md) — 转换算法及已证明的结果
  （[English](bms2dbms/tools/algorithm-en.md)）
- [dom.md](dom.md) — 扩展 Buchholz OCF 的 `dom` 函数与 BM4 各展开分支的对应
- `tools/normalize_sheet.py` — 仅规范化 BM4-Analysis 工作表中标签的格式，
  生成 `tmp/fixed-sheet/`（未纳入版本管理）及 `tools/omega_alpha_rows.tsv`
- 扩展 Buchholz $`\psi`$ ↔ **三行 DBMS**
  — $`\alpha\lt \varepsilon_0`$ [对应表1](ebp2dbms/sheet/1/README.md) / $`\varepsilon_0\leq\alpha`$ [对应表2](ebp2dbms/sheet/2/README.md)
  （[English](ebp2dbms/sheet/1/README-en.md)）。转换函数为
  [MrredsharkFan 的 `bmsToDbms`](https://github.com/MrredsharkFan/w-Y-global-lngi)
- 扩展 Buchholz $`\psi`$ ↔ 三元数列
  — 对应表
  $`M\leq\psi_0(\Omega_\omega)`$ [对应表0](ebp2bms/sheet/0/README.md) /
  $`\psi_0(\Omega_\omega)\leq M\lt \psi_0(\Omega_{\varepsilon_0})`$ [对应表1](ebp2bms/sheet/1/README.md) /
  $`\psi_0(\Omega_{\varepsilon_0})\leq M\leq\psi_0(\Omega_\Lambda)`$ [对应表2](ebp2bms/sheet/2/README.md)，
  $`\alpha\lt \varepsilon_0`$ [算法1](ebp2bms/algorithm/1/README.md) / $`\varepsilon_0\leq\alpha\lt \Lambda`$ [算法2](ebp2bms/algorithm/2/README.md)
  （[English](ebp2bms/sheet/0/README-en.md)）
