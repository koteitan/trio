[← Back](../README.md) | [Chinese (Simplified)](Epsilon-zh-Hans.md) | [Chinese (Traditional)](Epsilon-zh-Hant.md) | [English](Epsilon.md) | [Japanese](Epsilon-ja.md) | [Korean](Epsilon-ko.md)

# 僅用矩陣計算以 w 為底的冪和對數

[秩的定義](Rank-zh-Hant.md) | [Lean 計算步驟](Principal.lean) | [秩的證明](Epsilon.lean) | [ψ 側的證明](Logarithm.lean)

以下處理小於 SRO 的標準三行矩陣。B 為 BM4 的秩，w 為最小無窮序數。
根是第一個分量為 0 的列。對只有一個根的矩陣 A，I(A) 為僅用小於 A 且只有一個根的標準矩陣測得的秩，有 B(A) = w^I(A)。

## 已在全域證明的公式

```text
B(power M)     = w^B(M)
B(logarithm A) = I(A)
logarithm (power M) = M
power (logarithm A) = A
```

M 可以是空矩陣或有多個根的矩陣。A 為只有一個根的矩陣。
兩種計算得到的矩陣均為標準形。Lean 定理為 `power_spec`、`log_spec`、`log_pow`、`pow_log`。
這些證明不使用關於 ytosk 求值結果的猜想。

### 例子

| M | power M |
|---|---|
| 空 | (000) |
| (000) | (000)(100) |
| (000)(000) | (000)(100)(100) |
| (000)(110) | (000)(110) |
| (000)(110)(000) | (000)(110)(100) |
| (000)(110)(100) | (000)(110)(100)(210)(200) |

記示例第 4 行為 P，則 B(P) = eps(0)。第 5 行左邊為 eps(0)+1，右邊為 eps(0)*w。
第 6 行左邊為 eps(0)*w，在開頭加上 eps(0) 也不變。

## 證明要點

將 N 所有列的第一個分量加 1 後接在 P 後，記為 graft(P,N)。
當 P 只有一個根，且 P、N 及結果均為標準形時，有

```text
I(graft(P,N)) = I(P) + B(N)
```

這就是 `index_graft`。若 N 的末列為 (000)，左邊的矩陣以 (100) 結尾，兩邊各增加 1。對於其他非空 N，展開進入 graft 內部。每個展開結果都只有一個根，故兩邊可用相同的上確界公式。

B(M) 為 ε 數，即 w^B(M) = B(M) 的充要條件是以下三條（`iff_large`）。

- 只有一個根。
- 長度至少為 2。
- 任何位置都沒有 (100)。

記在 P 末尾追加 (110) 的標準形為 diag(P)。其各展開結果的秩構成從 0 開始反復將 x 替換為 w^(I(P)+x) 的序列。故 B(diag(P)) 為超過 I(P) 的最小 ε 數（`diag_fixed` 和 `least`）。
以 (100) 首次出現處為界的矩陣的秩介於這樣的 P 和 diag(P) 的秩之間，故不可能是 ε 數。反之，若不含 (100) 且末列不是 (110)，則複製次數至少為 2 的展開結果也保持上述三個條件。對此使用良基歸納法。

只將滿足上述三個條件的矩陣從小到大計數，記由小於 M 的這些矩陣給出的秩為 J(M)，則

```text
B(M) = eps(J(M))
J(M) = sup { J(N)+1 | N < M 且 N 滿足三個條件 }
```

成立（`number_rank`、`number_eq`）。在末尾追加一列 (110)，J 就增加 1（`number_step`）。

## 與 ψ 側的聯繫

對可數標準項 t，ytosk 的 `omega t` 的序數值等於 w^(t 的序數值)，這已在 `Logarithm.value_omega` 中證明。
對於單項 psi_0(b)，`Logarithm.exponent b` 返回其指數。
若 b 不小於 W_1，將 b 分為不小於 W_1 的部分 p 和剩餘部分 r。若 r 的首項大於 psi_0(p)，答案為 r，否則為 psi_0(p)+r。

對於選取同秩矩陣的 `Common.convert`，在對應矩陣存在的範圍內，
`convert(omega t) = power(convert t)` 成立（`Principal.convert`）。
t 屬於該範圍也等價於 omega t 屬於該範圍（`Principal.domain`）。

矩陣的秩與 ytosk 求值在全域是否一致仍是問題。若二者在 M 處相等，則在 power M 處相等
等價於 `evaluate(power M) = omega(evaluate M)`（`correct_power`）。

## SRO 的第三層

[矩陣形式](Third.lean) | [父子關係](Runs.lean) | [求值](Cascade.lean) | [逆向搜索](Path.lean) | [後綴](Peel.lean)

```text
A = SRO[k+1]
B = A[n+1]
F(x) = psi_0(W_(...W_x...))   其中 W 使用 k+1 次
evaluate(B) = F^(n+1)(w^2)
evaluate(B[m]) = F^(n+1)(w*m) = fs(evaluate(B),m)    (m > 0)
B[0] = A[n]
```

這裡 F 的冪表示迭代。k,n 為任意自然數。對正數 m，Lean 的逆向搜索從該項返回 B[m]（`Third.hits`）。
在 B 處下降性和共尾性也成立。這並不意味著 B 的所有後代都已證明秩保持性。
