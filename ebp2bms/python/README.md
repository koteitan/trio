[← Back](../README.md) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# Converting between extended Buchholz ψ-terms and trio sequences in Python

[Back to the translation](../README.md) | [Earlier construction](../algorithm/2/README-en.md) | [Ytosk evaluator](../../Ytosk/README.md)

Convert countable standard terms in extended Buchholz notation into BM4 matrices in normal form.
The inverse is also available. The range extends to `psi(I)` (SRO), handled separately as the endpoint.
Three-row matrices above SRO and uncountable terms are outside the scope.

## Usage

Run from the root of `trio/`. Only Python 3 and the code in this repository are needed for conversion.
The implementation resides in this directory. Relative symlinks remain at the old paths, so
`python3 -m ebp2bms` also works in place of `python3 -m ebp2bms.python` in the examples below.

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

- Normally supply the whole term. Use `--alpha a` for the earlier construction `M(a) = psi(W_a)`.
- `--reverse` checks that the input is standard before evaluation. You may omit trailing zeros in columns. Use `[]` for the empty matrix.
- `--trace` writes the expansion trace from SRO to standard error. `expand(n).take(k)` means expanding with n copies of the bad part and taking the first k columns.
- `--max-columns N` limits output to N columns and raises an error if the limit is exceeded. By default there is no column limit.

### Notation

| Input | Meaning |
|---|---|
| `0`, `1`, `2`, ... | Natural numbers |
| `w`, `W`, `W_a` | $`\omega`$, $`\Omega_1`$, $`\Omega_a=\psi_a(0)`$ |
| `psi(x)`, `p(x)` | $`\psi_0(x)`$ |
| `psi_a(x)`, `p_{a}(x)`, `psi(a,x)` | $`\psi_a(x)`$ |
| `+`, `*`, `^` | Ordinal addition, multiplication and exponentiation. Exponentiation associates to the right. `w2` means `w*2` |
| `e0`, `z0`, `phi(3,0)`, `G0` | Table abbreviations for `psi(W)`, `psi(W^2)`, `psi(W^3)` and `psi(W^W)`, respectively |
| `psi(I)`, `SRO` | Endpoint `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(2,0,0)` |

A subscript consists of the next atom. For example, `W_w^2` means `(W_w)^2`. To square the subscript, write `W_(w^2)`.
Calculations follow the definitions of [term operations](../proof/en/translation.md#operations-on-terms) and [normalization](../proof/en/translation.md#normalization).
The program finally checks the [normal form](../proof/en/psi.md#normal-forms) conditions. It does not normalize arbitrary nonstandard expressions.
For instance, it rejects `psi(W_psi(W_W))` because a component inside the subscript is too large.

Use `--sheet` **only when reading subscripts from the tables**.
Normally `psi_W_(u+1)(X)` has subscript `W_(u+1)`. In the table convention it means `psi_u(X)`.
For limit $`v`$, read `psi_W_v(X)` as `psi_v(X)`, as in the earlier `probe_fs.to_unit`.
Inverse conversion always prints the ordinary notation.

```python
from ebp2bms.python import encode, decode, parse_term, from_term, to_term

m = encode("psi(W_(w+1))")
assert encode(decode(m)) == m
t = parse_term("psi(W_w^2)")
assert to_term(from_term(t)) == t
```

Internally 0 is `()` and `psi_a(b)+c` is `(a,b,c)`. A matrix is a tuple of columns.
Only `encode` and `decode` handle the endpoint because it has no finite term.

## Conversion algorithm

The [converter](inverse.py) uses the [evaluator that normalizes at every step](../../tools/ytosk_eval2.py) and
[matrix expansion](../../tools/trio.py). It handles sums, powers and nested subscripts uniformly without consulting the tables.

Let $`X`$ be the target term, $`P`$ the confirmed prefix and $`U`$ the last matrix to overshoot the target.
Initially $`P=\varnothing`$ and $`U=S`$.

- If $`X=0`$, return the empty matrix.
- If $`X\gt 0`$, inspect $`U[1],U[2],U[4],\ldots`$ in turn. Doubling the copy count appends columns on the right, so skip the columns already read.
  - Let $`C`$ be the next column and put $`A=P\mathbin{\frown}(C)`$.
  - If $`E(A)=X`$, return $`A`$.
  - If $`E(A)\lt X`$, replace $`P`$ by $`A`$ and move to the next column.
  - If $`X\lt E(A)`$, keep $`P`$ and replace $`U`$ by $`A`$. Since $`A[1]=P`$, resume at the first column after $`P`$ in $`A[2]`$.

Each appended column triggers reevaluation of the entire matrix. For example, in the matrix for `psi(W_w^2)`
adding the final $`(1,1,1)`$ changes the preceding column's subscript from $`1`$ to $`\omega`$.

In the reverse direction compare target and candidate in lexicographic matrix order. Reject the input if the search fails to reach it within its column count.

### Guarantees

All candidates come from expansions of $`S`$ and taking prefixes. Repeated expansions deleting the last column give every such prefix.
Before returning, the program checks that the value equals the input standard term. Only the endpoint needs separate treatment because its evaluation is circular.

The [bound for the first expansion](../proof/en/graph.md) ensures that finitely many copies suffice to find the first candidate.
After this we use [descent and cofinality of evaluation](../proof/en/complete.md).

- If $`X\lt E(U)`$, some $`n`$ satisfies $`X\leq E(U[n])`$. Since $`U[n]`$ is a prefix of $`U[2^k]`$ for sufficiently large exponents, only finitely many columns are read for fixed $`U`$.
- Each replacement of $`U`$ gives a prefix of an expansion of the previous matrix. After leaving the endpoint the value of $`U`$ strictly decreases, so well-foundedness of standard terms bounds the number of replacements by a finite number.
- A final zero column gives $`E(A)=E(P)+1`$, leaving no standard term satisfying $`E(P)\lt X\lt E(A)`$.
- Uniqueness follows from [strict monotonicity of evaluation](../proof/en/order.md).

This justifies the prefix search mathematically. The program is subject to runtime limits such as recursion depth and available memory.

## Checking conversions in Lean

[certificate.py](certificate.py) generates a Lean file for a specific term and matrix to check the expansion trace from SRO
and the value. For instructions on checking the generated file,
see the [Lean guide](../lean/README.md).

```sh
python3 -m ebp2bms.python.certificate 'psi(W_w)' > /tmp/YtoskExample.lean
```

## Tests

```sh
nice -n 15 python3 -m unittest ebp2bms.python.test_inverse
nice -n 15 python3 -m ebp2bms.python.audit
nice -n 15 python3 -m ebp2bms.python.audit --full --table tmp/results.tsv
```

The [unit tests](test_inverse.py) enumerate all 15,891 countable standard terms with at most nine occurrences of psi, including occurrences in subscripts and counting 0 among the terms.
They check round trips and strict monotonicity. In the reverse direction they check round trips for 14,080 matrices obtained from SRO by repeatedly expanding with 1–3 copies and taking prefixes of up to seven columns.

The [table audit](audit.py) also uses `./bms -s` from yaBMS. Set its path with `--bms`.
The default input is the [TSV of pure rows](../../tools/omega_alpha_rows.tsv).
`--full` uses `tmp/fixed-sheet/to-psi-I.tsv` generated by [normalize_sheet.py](../../tools/normalize_sheet.py).
`--table` writes every row to a new TSV, while `--differences` writes only discrepancies.

| Data | Rows | Matches table | Nonstandard table entry | Different table value |
|---|---:|---:|---:|---:|
| psi(W_a) | 812 | 777 | 27 | 8 |
| Full table (including the 812 rows above) | 4,768 | 4,459 | 176 | 133 |

The full table contains 4,767 finite-term rows (including the empty matrix) and one endpoint row.
Every finite term had a reproducible expansion trace, and both reverse conversion and the [old evaluator](../../tools/ytosk_eval.py) recovered the original standard term.
There were 4,749 distinct standard terms with no order violations or collisions. We checked standardness by definition for the empty matrix and with yaBMS for all others.

For the normalized table labels in rows 3, 8 and 188, we chose one side of an equality in the same row.
We inferred the readings for the six rows below and recorded them as `kind=repair`. We left the converter and the source table unchanged.

| Row | Original fragment | Reading used for the check |
|---:|---|---|
| 1188 | `psi_w_` | `psi_W_` |
| 2619 | `w=1` | `w+1` |
| 2657 | `W_w_2` | `W_W_2` |
| 3013 | `)))*W` | `))*W)` |
| 3025 | `+si_` | `+psi_` |
| 3037 | `w2+!` | `w2+1` |

In the pure rows, the table matrix is standard but its value differs in rows 3480, 3552, 3706, 3709, 3923, 4303, 4369 and 4496.
For example, row 4369 reduces to the term in row 4392 because `w^3*W = W`.
A discrepancy alone does not establish an error in the source table.
