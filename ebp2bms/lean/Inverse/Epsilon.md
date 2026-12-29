[← Back](../README.md) | [Chinese (Simplified)](Epsilon-zh-Hans.md) | [Chinese (Traditional)](Epsilon-zh-Hant.md) | [English](Epsilon.md) | [Japanese](Epsilon-ja.md) | [Korean](Epsilon-ko.md)

# Computing powers and logarithms to base w using matrices alone

[Rank definition](Rank.md) | [Lean algorithm](Principal.lean) | [Rank proof](Epsilon.lean) | [Proof for ψ](Logarithm.lean)

We consider standard three-row matrices below SRO. Let B be the BM4 rank and w the least infinite ordinal.
A root is a column whose first entry is 0. For a matrix A with one root, I(A) measures its rank using only smaller standard matrices with one root. Then B(A) = w^I(A).

## Formulas proved throughout the domain

```text
B(power M)     = w^B(M)
B(logarithm A) = I(A)
logarithm (power M) = M
power (logarithm A) = A
```

M may be empty or have several roots. A has one root.
Both operations return standard matrices. The Lean theorems are `power_spec`, `log_spec`, `log_pow` and `pow_log`.
Their proofs use no conjecture about Ytosk evaluation.

### Examples

| M | power M |
|---|---|
| Empty | (000) |
| (000) | (000)(100) |
| (000)(000) | (000)(100)(100) |
| (000)(110) | (000)(110) |
| (000)(110)(000) | (000)(110)(100) |
| (000)(110)(100) | (000)(110)(100)(210)(200) |

Let P be the fourth example, with B(P) = eps(0). The fifth row has eps(0)+1 on the left and eps(0)*w on the right.
The sixth row has eps(0)*w on the left. Adding eps(0) at the front leaves it unchanged.

## Proof outline

Let graft(P,N) append N to P after increasing the first entry of each column of N by one.
If P has one root and P, N and the result are standard, then

```text
I(graft(P,N)) = I(P) + B(N)
```

by `index_graft`. When N ends in (000), the matrix on the left ends in (100) and both sides increase by one. For all other nonempty N, expansion takes place inside graft. Every expansion has one root, so the same supremum formula applies on both sides.

By `iff_large`, B(M) is an epsilon number, meaning w^B(M) = B(M), exactly when all three conditions hold.

- There is one root.
- The length is at least two.
- No column is (100).

Let diag(P) be the standard matrix formed by appending (110) to P. Its expansion ranks start at 0 and repeatedly replace x by w^(I(P)+x). Hence B(diag(P)) is the least epsilon number above I(P) (`diag_fixed` and `least`).
Splitting at the first (100) places the rank between those of such a P and diag(P), precluding an epsilon number. Conversely, if the matrix has no (100) and does not end in (110), expansions with at least two copies preserve the three conditions. Apply well-founded induction.

Enumerate only matrices satisfying these conditions in increasing order. Let J(M) be the rank obtained by counting those smaller than M. Then

```text
B(M) = eps(J(M))
J(M) = sup { J(N)+1 | N < M and N satisfies all three conditions }
```

by `number_rank` and `number_eq`. Appending one (110) increases J by one (`number_step`).

## Connection to ψ

For a countable standard term t, `Logarithm.value_omega` proves that the ordinal denoted by Ytosk's `omega t` equals w raised to the ordinal denoted by t.
Given a single term psi_0(b), `Logarithm.exponent b` returns its exponent.
For b at least W_1, split b into the part p at or above W_1 and remainder r. If the leading term of r exceeds psi_0(p), return r. Otherwise return psi_0(p)+r.

For `Common.convert`, which selects a matrix of equal rank, wherever such a matrix exists we have
`convert(omega t) = power(convert t)` (`Principal.convert`).
Moreover t belongs to this domain exactly when omega t does (`Principal.domain`).

Global agreement of matrix rank and Ytosk evaluation remains open here. Assuming agreement at M, agreement at power M is equivalent to
`evaluate(power M) = omega(evaluate M)` (`correct_power`).

## Third stage of SRO

[Matrix form](Third.lean) | [Parents and children](Runs.lean) | [Evaluation](Cascade.lean) | [Inverse search](Path.lean) | [Suffix](Peel.lean)

```text
A = SRO[k+1]
B = A[n+1]
F(x) = psi_0(W_(...W_x...))   with k+1 occurrences of W
evaluate(B) = F^(n+1)(w^2)
evaluate(B[m]) = F^(n+1)(w*m) = fs(evaluate(B),m)    (m > 0)
B[0] = A[n]
```

Powers of F denote iteration. The indices k,n are arbitrary natural numbers. For positive m the Lean inverse search returns B[m] from this term (`Third.hits`).
Descent and cofinality also hold at B. Rank preservation for all descendants of B is a further claim.
