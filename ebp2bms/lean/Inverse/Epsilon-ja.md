[← Back](../README.md) | [Chinese (Simplified)](Epsilon-zh-Hans.md) | [Chinese (Traditional)](Epsilon-zh-Hant.md) | [English](Epsilon.md) | [Japanese](Epsilon-ja.md) | [Korean](Epsilon-ko.md)

# 行列だけで w の冪と対数を計算する

[階数の定義](Rank-ja.md) | [Lean の計算手順](Principal.lean) | [階数の証明](Epsilon.lean) | [ψ 側の証明](Logarithm.lean)

以下では SRO 未満の標準3行行列を扱う。B は BM4 の階数、w は最小の無限順序数。
根は第1成分が 0 の列。根が1つの行列 A について、I(A) は A より小さい根が1つの標準行列だけを使って測った階数で、B(A) = w^I(A) になる。

## 全域で証明した式

```text
B(power M)     = w^B(M)
B(logarithm A) = I(A)
logarithm (power M) = M
power (logarithm A) = A
```

M は空行列でも、根が複数あってもよい。A は根が1つの行列。
両方の計算で得られる行列は標準形。Lean の定理は `power_spec`、`log_spec`、`log_pow`、`pow_log`。
これらの証明で ytosk の評価値についての予想は使わない。

### 例

| M | power M |
|---|---|
| 空 | (000) |
| (000) | (000)(100) |
| (000)(000) | (000)(100)(100) |
| (000)(110) | (000)(110) |
| (000)(110)(000) | (000)(110)(100) |
| (000)(110)(100) | (000)(110)(100)(210)(200) |

例の4行目を P とすると B(P) = eps(0)。5行目の左辺は eps(0)+1、右辺は eps(0)*w。
6行目の左辺は eps(0)*w で、先頭の eps(0) を足しても変わらない。

## 証明の要点

P に続けて、N の全列の第1成分を1増やしたものを置く。これを graft(P,N) と書く。
P は根が1つで、P と N と結果がすべて標準形のとき

```text
I(graft(P,N)) = I(P) + B(N)
```

となる。これが `index_graft`。N の末尾が (000) のときは左辺の行列が (100) で終わり、両辺が1ずつ増える。それ以外の空でない N では、展開が graft の内側に入る。どの展開先も根が1つなので、両辺に同じ上限の式が使える。

B(M) がイプシロン数、すなわち w^B(M) = B(M) となる必要十分条件は次の3つ（`iff_large`）。

- 根が1つ。
- 長さが2以上。
- (100) がどこにもない。

P の末尾に (110) を付けた標準形を diag(P) とする。その展開先の階数は、0 から始めて x を w^(I(P)+x) に置き換えた列になる。よって B(diag(P)) は I(P) を超える最小のイプシロン数（`diag_fixed` と `least`）。
(100) の初出を境にした行列の階数は、このような P と diag(P) の間に入るためイプシロン数にはなれない。逆に (100) を含まず、末尾が (110) でもなければ、2コピー以上の展開先でも上記3条件が保たれる。これに整礎帰納法を使う。

上記3条件を満たす行列だけを小さい順に数え、M より小さいものについての階数を J(M) とすると

```text
B(M) = eps(J(M))
J(M) = sup { J(N)+1 | N < M かつ N が3条件を満たす }
```

となる（`number_rank`、`number_eq`）。(110) を末尾に1列付けると J は1増える（`number_step`）。

## ψ 側との接続

可算標準項 t について、ytosk の `omega t` の順序数値が w^(t の順序数値) に等しいことを `Logarithm.value_omega` で証明した。
単項 psi_0(b) を受け取ったら `Logarithm.exponent b` がその指数を返す。
b が W_1 以上なら、b を W_1 以上の部分 p と残り r に分ける。r の先頭が psi_0(p) より大きければ r、そうでなければ psi_0(p)+r が答え。

同じ階数の行列を選ぶ `Common.convert` については、対応する行列が存在する範囲で
`convert(omega t) = power(convert t)` が成り立つ（`Principal.convert`）。
この範囲に t が入ることと omega t が入ることも同値（`Principal.domain`）。

行列の階数と ytosk の評価が全域で一致するかは残る。M で一致するなら、power M で一致することは
`evaluate(power M) = omega(evaluate M)` と同値（`correct_power`）。

## SRO の3段目

[行列の形](Third.lean) | [親子関係](Runs.lean) | [評価](Cascade.lean) | [逆探索](Path.lean) | [接尾部](Peel.lean)

```text
A = SRO[k+1]
B = A[n+1]
F(x) = psi_0(W_(...W_x...))   ただし W を k+1 回使う
evaluate(B) = F^(n+1)(w^2)
evaluate(B[m]) = F^(n+1)(w*m) = fs(evaluate(B),m)    (m > 0)
B[0] = A[n]
```

ここで F の冪は反復。k,n は任意の自然数。正の m では Lean の逆探索はこの項から B[m] を返す（`Third.hits`）。
B での降下と共終性も成立する。B の全子孫で階数保存が証明されたことまでは意味しない。
