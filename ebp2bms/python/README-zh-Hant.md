[← Back](../README.md) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 用 Python 雙向轉換擴展 Buchholz ψ 項與三元數列

[返回翻譯映射](../README-zh-Hant.md) | [原構造方法](../algorithm/2/README.md) | [Ytosk 求值器](../../Ytosk/README.md)

將擴展 Buchholz 的可數標準項轉換為 BM4 的標準形矩陣。
也支持反向轉換。範圍直至 `psi(I)`（SRO）。SRO 作為端點單獨處理。
超過 SRO 的三行矩陣與不可數項不在範圍內。

## 使用方法

在 `trio/` 的根目錄運行。轉換僅使用 Python 3 和本倉庫的代碼。
實現在本目錄。原路徑保留了相對鏈接，
因此下例中的 `python3 -m ebp2bms.python` 也可寫成 `python3 -m ebp2bms`。

```console
$ python3 -m ebp2bms.python 'psi(W_w^2)'
(0,0,0)(1,1,1)(2,1,0)(1,1,1)
$ python3 -m ebp2bms.python --reverse '(0,0,0)(1,1,1)(2,1,0)(1,1,1)'
p(p_{p(1)}(p_{p(1)}(0)))
$ python3 -m ebp2bms.python --alpha 'W_2'
(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,2,0)
$ python3 -m ebp2bms.python --trace 'psi(W_W_W)'
expand(2).take(7)
(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)
```

- 通常傳入完整的項。`--alpha a` 構造舊版的 `M(a) = psi(W_a)`。
- `--reverse` 先確認輸入為標準形再求值。也能讀取省略末尾 0 的列。空矩陣為 `[]`。
- `--trace` 將從 SRO 開始的展開步驟寫入標準錯誤流。`expand(n).take(k)` 表示依次排放壞部的 n 個副本後取前 k 列。
- `--max-columns N` 限制輸出至多為 N 列。超過則報錯退出。省略時不限制列數。

### 記法

| 輸入 | 含義 |
|---|---|
| `0`, `1`, `2`, ... | 自然數 |
| `w`, `W`, `W_a` | $`\omega`$、$`\Omega_1`$、$`\Omega_a=\psi_a(0)`$ |
| `psi(x)`, `p(x)` | $`\psi_0(x)`$ |
| `psi_a(x)`, `p_{a}(x)`, `psi(a,x)` | $`\psi_a(x)`$ |
| `+`, `*`, `^` | 序數的加法、乘法和冪。冪按右結合解析。`w2` 等於 `w*2` |
| `e0`, `z0`, `phi(3,0)`, `G0` | 表中的簡寫。依次為 `psi(W)`, `psi(W^2)`, `psi(W^3)`, `psi(W^W)` |
| `psi(I)`, `SRO` | 端點 `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(2,0,0)` |

下標為緊隨其後的一個原子。例如 `W_w^2` 即 `(W_w)^2`。要使下標平方，寫作 `W_(w^2)`。
計算遵循[項的運算](../proof/zh-Hant/translation.md#項的運算)與[標準化](../proof/zh-Hant/translation.md#標準化)。
最後檢驗[標準形](../proof/zh-Hant/psi.md#標準形)條件。不提供將任意非標準表達式規範化的功能。
例如，`psi(W_psi(W_W))` 的下標中有過大的分量，因此不被接受。

**僅在讀取表中的下標時**加入 `--sheet`。
通常 `psi_W_(u+1)(X)` 的下標為 `W_(u+1)`。在表中則將其讀作 `psi_u(X)`。
對於極限 $`v`$，`psi_W_v(X)` 與舊版 `probe_fs.to_unit` 一樣讀作 `psi_v(X)`。
反向轉換的輸出一律採用常規讀法。

```python
from ebp2bms.python import encode, decode, parse_term, from_term, to_term

m = encode("psi(W_(w+1))")
assert encode(decode(m)) == m
t = parse_term("psi(W_w^2)")
assert to_term(from_term(t)) == t
```

內部將 0 表示為 `()`，將 `psi_a(b)+c` 表示為 `(a,b,c)`。矩陣是由各列組成的元組。
端點沒有有限的項，故僅通過 `encode` 和 `decode` 處理。

## 轉換方法

[轉換器](inverse.py)使用[每一步都標準化的求值器](../../tools/ytosk_eval2.py)和
[矩陣展開](../../tools/trio.py)。無需查閱對應表，用同一套步驟處理和、冪與嵌套下標。

記目標項為 $`X`$，已確定的前綴為 $`P`$，上一次超過目標的矩陣為 $`U`$。
初始值為 $`P=\varnothing`$、$`U=S`$。

- 若 $`X=0`$，則返回空矩陣。
- 若 $`X\gt 0`$，則依次檢查 $`U[1],U[2],U[4],\ldots`$。複製次數翻倍時只在右側增加新列，因此跳過已讀的列。
  - 將下一列記為 $`C`$，令 $`A=P\mathbin{\frown}(C)`$。
  - 若 $`E(A)=X`$，則返回 $`A`$。
  - 若 $`E(A)\lt X`$，則把 $`P`$ 換成 $`A`$，繼續檢查下一列。
  - 若 $`X\lt E(A)`$，則保持 $`P`$ 不變，把 $`U`$ 換成 $`A`$。由於 $`A[1]=P`$，從 $`A[2]`$ 中緊隨 $`P`$ 的列開始重新檢查。

每追加一列，都對整個矩陣求值。例如，在 `psi(W_w^2)` 對應的矩陣中，
追加末列 $`(1,1,1)`$ 會將前一列的下標從 $`1`$ 改為 $`\omega`$。

反向轉換時按矩陣的字典序比較目標和候選。若檢查到輸入的列數仍未到達輸入本身，則拒絕該輸入。

### 可以保證的性質

所有候選都由 $`S`$ 經展開與取前綴得到。取前綴可通過反復進行刪除末列的展開來實現。
輸出時核對求值結果是否等於輸入的標準項。僅端點因求值會出現循環而單獨處理。

由[首次展開可以超過目標的理由](../proof/zh-Hant/graph.md)可知，複製有限次就能找到第一個候選。
之後使用[求值的下降性與共尾性](../proof/zh-Hant/complete.md)。

- 若 $`X\lt E(U)`$，則存在 $`n`$ 使 $`X\leq E(U[n])`$。由於 $`U[n]`$ 是充分大的 $`U[2^k]`$ 的前綴，故固定 $`U`$ 時所讀取的列數有限。
- 每次替換 $`U`$ 時，新矩陣都是舊矩陣某次展開的前綴。離開端點後，$`U`$ 的值嚴格減小。由標準項的良基性可知替換次數也有限。
- 若末列為零列，則 $`E(A)=E(P)+1`$，故沒有滿足 $`E(P)\lt X\lt E(A)`$ 的標準項。
- 輸出的唯一性由[求值的嚴格單調性](../proof/zh-Hant/order.md)推出。

這是使用前綴搜索的數學依據。實際程序受運行環境中遞歸深度、內存等限制。

## 用 Lean 檢驗轉換結果

對於具體的項和矩陣，[certificate.py](certificate.py) 輸出一個文件，以便用 Lean 檢驗從 SRO 開始的展開步驟
及求值結果。生成文件的檢驗方法
見 [Lean 說明](../lean/README-zh-Hant.md)。

```sh
python3 -m ebp2bms.python.certificate 'psi(W_w)' > /tmp/YtoskExample.lean
```

## 檢驗

```sh
nice -n 15 python3 -m unittest ebp2bms.python.test_inverse
nice -n 15 python3 -m ebp2bms.python.audit
nice -n 15 python3 -m ebp2bms.python.audit --full --table tmp/results.tsv
```

[單元測試](test_inverse.py)枚舉下標在內 psi 出現次數不超過 9 的全部 15,891 個可數標準項（包括 0），
檢驗往返和嚴格單調性。反方向也從 SRO 開始，反復以複製次數 1 至 3 展開並取至多 7 列的前綴，對這樣得到的 14,080 個矩陣檢驗往返。

[表格檢驗](audit.py)還用到 yaBMS 的 `./bms -s`。路徑可通過 `--bms` 更改。
默認輸入為[純淨行的 TSV](../../tools/omega_alpha_rows.tsv)。
`--full` 使用 [normalize_sheet.py](../../tools/normalize_sheet.py) 生成的 `tmp/fixed-sheet/to-psi-I.tsv`。
`--table` 將全部行寫入新的 TSV，`--differences` 只寫入不一致的行。

| 對象 | 行數 | 與表一致 | 表中非標準 | 表中求值結果不同 |
|---|---:|---:|---:|---:|
| psi(W_a) | 812 | 777 | 27 | 8 |
| 全部（包括上述 812 行） | 4,768 | 4,459 | 176 | 133 |

其中有限項共 4,767 行（含空矩陣），端點 1 行。
對所有有限項均可重現展開步驟，且反向轉換和[舊求值器](../../tools/ytosk_eval.py)都能還原原標準項。
各不相同的標準項共 4,749 個，違反順序與衝突的情況都為 0。空矩陣按定義確認其標準性，其餘全部用 yaBMS 確認。

對於表中規範化後的標籤，第 3、8、188 行採用了該行等式的一側。
另有以下 6 行推定了讀法。已記錄為 `kind=repair`，未在轉換程序本體或原表中加入修正。

| 行 | 原文位置 | 檢驗時的讀法 |
|---:|---|---|
| 1188 | `psi_w_` | `psi_W_` |
| 2619 | `w=1` | `w+1` |
| 2657 | `W_w_2` | `W_W_2` |
| 3013 | `)))*W` | `))*W)` |
| 3025 | `+si_` | `+psi_` |
| 3037 | `w2+!` | `w2+1` |

在純淨行中，表中矩陣也滿足標準形但值不同的是第 3480、3552、3706、3709、3923、4303、4369、4496 行。
例如，第 4369 行有 `w^3*W = W`，故與第 4392 行為同一項。
不能斷定所有與表不一致的行都是表中的錯誤。
