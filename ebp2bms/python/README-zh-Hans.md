[← Back](../README.md) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 用 Python 双向转换扩展 Buchholz ψ 项与三元数列

[返回翻译映射](../README-zh-Hans.md) | [原构造方法](../algorithm/2/README.md) | [Ytosk 求值器](../../Ytosk/README.md)

将扩展 Buchholz 的可数标准项转换为 BM4 的标准形矩阵。
也支持反向转换。范围直至 `psi(I)`（SRO）。SRO 作为端点单独处理。
超过 SRO 的三行矩阵与不可数项不在范围内。

## 使用方法

在 `trio/` 的根目录运行。转换仅使用 Python 3 和本仓库的代码。
实现在本目录。原路径保留了相对链接，
因此下例中的 `python3 -m ebp2bms.python` 也可写成 `python3 -m ebp2bms`。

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

- 通常传入完整的项。`--alpha a` 构造旧版的 `M(a) = psi(W_a)`。
- `--reverse` 先确认输入为标准形再求值。也能读取省略末尾 0 的列。空矩阵为 `[]`。
- `--trace` 将从 SRO 开始的展开步骤写入标准错误流。`expand(n).take(k)` 表示依次排放坏部的 n 个副本后取前 k 列。
- `--max-columns N` 限制输出至多为 N 列。超过则报错退出。省略时不限制列数。

### 记法

| 输入 | 含义 |
|---|---|
| `0`, `1`, `2`, ... | 自然数 |
| `w`, `W`, `W_a` | $`\omega`$、$`\Omega_1`$、$`\Omega_a=\psi_a(0)`$ |
| `psi(x)`, `p(x)` | $`\psi_0(x)`$ |
| `psi_a(x)`, `p_{a}(x)`, `psi(a,x)` | $`\psi_a(x)`$ |
| `+`, `*`, `^` | 序数的加法、乘法和幂。幂按右结合解析。`w2` 等于 `w*2` |
| `e0`, `z0`, `phi(3,0)`, `G0` | 表中的简写。依次为 `psi(W)`, `psi(W^2)`, `psi(W^3)`, `psi(W^W)` |
| `psi(I)`, `SRO` | 端点 `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(2,0,0)` |

下标为紧随其后的一个原子。例如 `W_w^2` 即 `(W_w)^2`。要使下标平方，写作 `W_(w^2)`。
计算遵循[项的运算](../proof/zh-Hans/translation.md#项的运算)与[标准化](../proof/zh-Hans/translation.md#标准化)。
最后检验[标准形](../proof/zh-Hans/psi.md#标准形)条件。不提供将任意非标准表达式规范化的功能。
例如，`psi(W_psi(W_W))` 的下标中有过大的分量，因此不被接受。

**仅在读取表中的下标时**加入 `--sheet`。
通常 `psi_W_(u+1)(X)` 的下标为 `W_(u+1)`。在表中则将其读作 `psi_u(X)`。
对于极限 $`v`$，`psi_W_v(X)` 与旧版 `probe_fs.to_unit` 一样读作 `psi_v(X)`。
反向转换的输出一律采用常规读法。

```python
from ebp2bms.python import encode, decode, parse_term, from_term, to_term

m = encode("psi(W_(w+1))")
assert encode(decode(m)) == m
t = parse_term("psi(W_w^2)")
assert to_term(from_term(t)) == t
```

内部将 0 表示为 `()`，将 `psi_a(b)+c` 表示为 `(a,b,c)`。矩阵是由各列组成的元组。
端点没有有限的项，故仅通过 `encode` 和 `decode` 处理。

## 转换方法

[转换器](inverse.py)使用[每一步都标准化的求值器](../../tools/ytosk_eval2.py)和
[矩阵展开](../../tools/trio.py)。无需查阅对应表，用同一套步骤处理和、幂与嵌套下标。

记目标项为 $`X`$，已确定的前缀为 $`P`$，上一次超过目标的矩阵为 $`U`$。
初始值为 $`P=\varnothing`$、$`U=S`$。

- 若 $`X=0`$，则返回空矩阵。
- 若 $`X\gt 0`$，则依次检查 $`U[1],U[2],U[4],\ldots`$。复制次数翻倍时只在右侧增加新列，因此跳过已读的列。
  - 将下一列记为 $`C`$，令 $`A=P\mathbin{\frown}(C)`$。
  - 若 $`E(A)=X`$，则返回 $`A`$。
  - 若 $`E(A)\lt X`$，则把 $`P`$ 换成 $`A`$，继续检查下一列。
  - 若 $`X\lt E(A)`$，则保持 $`P`$ 不变，把 $`U`$ 换成 $`A`$。由于 $`A[1]=P`$，从 $`A[2]`$ 中紧随 $`P`$ 的列开始重新检查。

每追加一列，都对整个矩阵求值。例如，在 `psi(W_w^2)` 对应的矩阵中，
追加末列 $`(1,1,1)`$ 会将前一列的下标从 $`1`$ 改为 $`\omega`$。

反向转换时按矩阵的字典序比较目标和候选。若检查到输入的列数仍未到达输入本身，则拒绝该输入。

### 可以保证的性质

所有候选都由 $`S`$ 经展开与取前缀得到。取前缀可通过反复进行删除末列的展开来实现。
输出时核对求值结果是否等于输入的标准项。仅端点因求值会出现循环而单独处理。

由[首次展开可以超过目标的理由](../proof/zh-Hans/graph.md)可知，复制有限次就能找到第一个候选。
之后使用[求值的下降性与共尾性](../proof/zh-Hans/complete.md)。

- 若 $`X\lt E(U)`$，则存在 $`n`$ 使 $`X\leq E(U[n])`$。由于 $`U[n]`$ 是充分大的 $`U[2^k]`$ 的前缀，故固定 $`U`$ 时所读取的列数有限。
- 每次替换 $`U`$ 时，新矩阵都是旧矩阵某次展开的前缀。离开端点后，$`U`$ 的值严格减小。由标准项的良基性可知替换次数也有限。
- 若末列为零列，则 $`E(A)=E(P)+1`$，故没有满足 $`E(P)\lt X\lt E(A)`$ 的标准项。
- 输出的唯一性由[求值的严格单调性](../proof/zh-Hans/order.md)推出。

这是使用前缀搜索的数学依据。实际程序受运行环境中递归深度、内存等限制。

## 用 Lean 检验转换结果

对于具体的项和矩阵，[certificate.py](certificate.py) 输出一个文件，以便用 Lean 检验从 SRO 开始的展开步骤
及求值结果。生成文件的检验方法
见 [Lean 说明](../lean/README-zh-Hans.md)。

```sh
python3 -m ebp2bms.python.certificate 'psi(W_w)' > /tmp/YtoskExample.lean
```

## 检验

```sh
nice -n 15 python3 -m unittest ebp2bms.python.test_inverse
nice -n 15 python3 -m ebp2bms.python.audit
nice -n 15 python3 -m ebp2bms.python.audit --full --table tmp/results.tsv
```

[单元测试](test_inverse.py)枚举下标在内 psi 出现次数不超过 9 的全部 15,891 个可数标准项（包括 0），
检验往返和严格单调性。反方向也从 SRO 开始，反复以复制次数 1 至 3 展开并取至多 7 列的前缀，对这样得到的 14,080 个矩阵检验往返。

[表格检验](audit.py)还用到 yaBMS 的 `./bms -s`。路径可通过 `--bms` 更改。
默认输入为[纯净行的 TSV](../../tools/omega_alpha_rows.tsv)。
`--full` 使用 [normalize_sheet.py](../../tools/normalize_sheet.py) 生成的 `tmp/fixed-sheet/to-psi-I.tsv`。
`--table` 将全部行写入新的 TSV，`--differences` 只写入不一致的行。

| 对象 | 行数 | 与表一致 | 表中非标准 | 表中求值结果不同 |
|---|---:|---:|---:|---:|
| psi(W_a) | 812 | 777 | 27 | 8 |
| 全部（包括上述 812 行） | 4,768 | 4,459 | 176 | 133 |

其中有限项共 4,767 行（含空矩阵），端点 1 行。
对所有有限项均可重现展开步骤，且反向转换和[旧求值器](../../tools/ytosk_eval.py)都能还原原标准项。
各不相同的标准项共 4,749 个，违反顺序与冲突的情况都为 0。空矩阵按定义确认其标准性，其余全部用 yaBMS 确认。

对于表中规范化后的标签，第 3、8、188 行采用了该行等式的一侧。
另有以下 6 行推定了读法。已记录为 `kind=repair`，未在转换程序本体或原表中加入修正。

| 行 | 原文位置 | 检验时的读法 |
|---:|---|---|
| 1188 | `psi_w_` | `psi_W_` |
| 2619 | `w=1` | `w+1` |
| 2657 | `W_w_2` | `W_W_2` |
| 3013 | `)))*W` | `))*W)` |
| 3025 | `+si_` | `+psi_` |
| 3037 | `w2+!` | `w2+1` |

在纯净行中，表中矩阵也满足标准形但值不同的是第 3480、3552、3706、3709、3923、4303、4369、4496 行。
例如，第 4369 行有 `w^3*W = W`，故与第 4392 行为同一项。
不能断定所有与表不一致的行都是表中的错误。
