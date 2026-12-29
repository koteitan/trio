[← Back](./) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 三元數列系統終止性的構造性證明（未完成）

## 課題與成果

| 課題 | 狀態 |
|---|---|
| [三元數列系統終止性的構造性證明](#終止性的構造性證明) | 未完成 |
| [從擴展 Buchholz ψ 函數到三元數列系統的翻譯映射](ebp2bms/README-zh-Hant.md) | 已形式化證明 |

翻譯映射聯繫可數標準 ψ 項與小於 SRO 的標準三元數列。
[主定理及證明](ebp2bms/README-zh-Hant.md#主定理)討論雙向轉換及秩的一致性。
可用 [Python 版](ebp2bms/python/README-zh-Hant.md)計算具體實例。

<a id="終止性的構造性證明"></a>

## 終止性的構造性證明（未完成）

[Lean 代碼](lean/) · [證明結構](lean/Final.lean) · [研究記錄](STATUS.md)

繼[二元數列終止性的證明](https://github.com/koteitan/yet-another-pss-proof)之後，
我們的目標是從語法出發，證明三行 Bashicu 矩陣的展開必然終止。
首先考慮第 $`3`$ 個分量 $`z`$ 滿足 $`z\lt 2`$ 的範圍。

生成元是把第 $`3`$ 個分量截斷在 $`1`$ 的對角序列。對 $`v\geq 1`$ 有

```math
(0,0,0)(1,1,1)(2,2,2)[v]
=(0,0,0)(1,1,1)\cdots(v,v,1).
```

這裡 $`v`$ 是複製次數。這一片段包含 BM4-Analysis 中直至 $`\psi(K)`$（弱緊致）的主幹。
展開規則遵循 Koteitan 的《[Bashicu 矩陣的數學定義](https://googology.fandom.com/ja/wiki/ユーザーブログ:Koteitan/バシク行列の数式的定義)》中的 BM4 一節。該節也定義了上升矩陣 $`A_{xy}`$。

- [lean/](lean/) 存放終止性構造性證明的形式化代碼。
- [tools/](tools/) 存放 BM4 的可執行模型及驗證程序。

## 資料

- [bms2dbms/tools/README.md](bms2dbms/tools/README.md) — CLI `bms2dbms` / `dbms2yseq` / `bms2yseq`
  （兩行 BMS 標準形 <-> DBMS 標準形 <-> Y 數列）的使用方法（[English](bms2dbms/tools/README-en.md)），
  [algorithm.md](bms2dbms/tools/algorithm.md) — 轉換算法及已證明的結果
  （[English](bms2dbms/tools/algorithm-en.md)）
- [dom.md](dom.md) — 擴展 Buchholz OCF 的 `dom` 函數與 BM4 各展開分支的對應
- `tools/normalize_sheet.py` — 僅規範化 BM4-Analysis 工作表中標籤的格式，
  生成 `tmp/fixed-sheet/`（未納入版本管理）及 `tools/omega_alpha_rows.tsv`
- 擴展 Buchholz $`\psi`$ ↔ **三行 DBMS**
  — $`\alpha\lt \varepsilon_0`$ [對應表1](ebp2dbms/sheet/1/README.md) / $`\varepsilon_0\leq\alpha`$ [對應表2](ebp2dbms/sheet/2/README.md)
  （[English](ebp2dbms/sheet/1/README-en.md)）。轉換函數為
  [MrredsharkFan 的 `bmsToDbms`](https://github.com/MrredsharkFan/w-Y-global-lngi)
- 擴展 Buchholz $`\psi`$ ↔ 三元數列
  — 對應表
  $`M\leq\psi_0(\Omega_\omega)`$ [對應表0](ebp2bms/sheet/0/README.md) /
  $`\psi_0(\Omega_\omega)\leq M\lt \psi_0(\Omega_{\varepsilon_0})`$ [對應表1](ebp2bms/sheet/1/README.md) /
  $`\psi_0(\Omega_{\varepsilon_0})\leq M\leq\psi_0(\Omega_\Lambda)`$ [對應表2](ebp2bms/sheet/2/README.md)，
  $`\alpha\lt \varepsilon_0`$ [算法1](ebp2bms/algorithm/1/README.md) / $`\varepsilon_0\leq\alpha\lt \Lambda`$ [算法2](ebp2bms/algorithm/2/README.md)
  （[English](ebp2bms/sheet/0/README-en.md)）
