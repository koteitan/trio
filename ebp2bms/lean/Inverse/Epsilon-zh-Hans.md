[← Back](../README.md) | [Chinese (Simplified)](Epsilon-zh-Hans.md) | [Chinese (Traditional)](Epsilon-zh-Hant.md) | [English](Epsilon.md) | [Japanese](Epsilon-ja.md) | [Korean](Epsilon-ko.md)

# 仅用矩阵计算以 w 为底的幂和对数

[秩的定义](Rank-zh-Hans.md) | [Lean 计算步骤](Principal.lean) | [秩的证明](Epsilon.lean) | [ψ 侧的证明](Logarithm.lean)

以下处理小于 SRO 的标准三行矩阵。B 为 BM4 的秩，w 为最小无穷序数。
根是第一个分量为 0 的列。对只有一个根的矩阵 A，I(A) 为仅用小于 A 且只有一个根的标准矩阵测得的秩，有 B(A) = w^I(A)。

## 已在全域证明的公式

```text
B(power M)     = w^B(M)
B(logarithm A) = I(A)
logarithm (power M) = M
power (logarithm A) = A
```

M 可以是空矩阵或有多个根的矩阵。A 为只有一个根的矩阵。
两种计算得到的矩阵均为标准形。Lean 定理为 `power_spec`、`log_spec`、`log_pow`、`pow_log`。
这些证明不使用关于 ytosk 求值结果的猜想。

### 例子

| M | power M |
|---|---|
| 空 | (000) |
| (000) | (000)(100) |
| (000)(000) | (000)(100)(100) |
| (000)(110) | (000)(110) |
| (000)(110)(000) | (000)(110)(100) |
| (000)(110)(100) | (000)(110)(100)(210)(200) |

记示例第 4 行为 P，则 B(P) = eps(0)。第 5 行左边为 eps(0)+1，右边为 eps(0)*w。
第 6 行左边为 eps(0)*w，在开头加上 eps(0) 也不变。

## 证明要点

将 N 所有列的第一个分量加 1 后接在 P 后，记为 graft(P,N)。
当 P 只有一个根，且 P、N 及结果均为标准形时，有

```text
I(graft(P,N)) = I(P) + B(N)
```

这就是 `index_graft`。若 N 的末列为 (000)，左边的矩阵以 (100) 结尾，两边各增加 1。对于其他非空 N，展开进入 graft 内部。每个展开结果都只有一个根，故两边可用相同的上确界公式。

B(M) 为 ε 数，即 w^B(M) = B(M) 的充要条件是以下三条（`iff_large`）。

- 只有一个根。
- 长度至少为 2。
- 任何位置都没有 (100)。

记在 P 末尾追加 (110) 的标准形为 diag(P)。其各展开结果的秩构成从 0 开始反复将 x 替换为 w^(I(P)+x) 的序列。故 B(diag(P)) 为超过 I(P) 的最小 ε 数（`diag_fixed` 和 `least`）。
以 (100) 首次出现处为界的矩阵的秩介于这样的 P 和 diag(P) 的秩之间，故不可能是 ε 数。反之，若不含 (100) 且末列不是 (110)，则复制次数至少为 2 的展开结果也保持上述三个条件。对此使用良基归纳法。

只将满足上述三个条件的矩阵从小到大计数，记由小于 M 的这些矩阵给出的秩为 J(M)，则

```text
B(M) = eps(J(M))
J(M) = sup { J(N)+1 | N < M 且 N 满足三个条件 }
```

成立（`number_rank`、`number_eq`）。在末尾追加一列 (110)，J 就增加 1（`number_step`）。

## 与 ψ 侧的联系

对可数标准项 t，ytosk 的 `omega t` 的序数值等于 w^(t 的序数值)，这已在 `Logarithm.value_omega` 中证明。
对于单项 psi_0(b)，`Logarithm.exponent b` 返回其指数。
若 b 不小于 W_1，将 b 分为不小于 W_1 的部分 p 和剩余部分 r。若 r 的首项大于 psi_0(p)，答案为 r，否则为 psi_0(p)+r。

对于选取同秩矩阵的 `Common.convert`，在对应矩阵存在的范围内，
`convert(omega t) = power(convert t)` 成立（`Principal.convert`）。
t 属于该范围也等价于 omega t 属于该范围（`Principal.domain`）。

矩阵的秩与 ytosk 求值在全域是否一致仍是问题。若二者在 M 处相等，则在 power M 处相等
等价于 `evaluate(power M) = omega(evaluate M)`（`correct_power`）。

## SRO 的第三层

[矩阵形式](Third.lean) | [父子关系](Runs.lean) | [求值](Cascade.lean) | [逆向搜索](Path.lean) | [后缀](Peel.lean)

```text
A = SRO[k+1]
B = A[n+1]
F(x) = psi_0(W_(...W_x...))   其中 W 使用 k+1 次
evaluate(B) = F^(n+1)(w^2)
evaluate(B[m]) = F^(n+1)(w*m) = fs(evaluate(B),m)    (m > 0)
B[0] = A[n]
```

这里 F 的幂表示迭代。k,n 为任意自然数。对正数 m，Lean 的逆向搜索从该项返回 B[m]（`Third.hits`）。
在 B 处下降性和共尾性也成立。这并不意味着 B 的所有后代都已证明秩保持性。
