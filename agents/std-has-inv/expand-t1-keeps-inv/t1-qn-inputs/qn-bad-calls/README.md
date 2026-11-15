[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-bad-calls

the facts at a bad call: the witness of a failing comparison is a bad call, `V < A`, the bump grandchildren in `D` are at or after `r`, the window summands are `◁ A` (`wit`, `vlt`, `kids`, `window`)

Status: 🚨 open

## Lemma

At a step of type `t = 1` with `P_0(x) ≠ r`, `A = o(r) = ψ_μ(br)`, `ζ_m = gamS μ br seed m`, for every `m`:

- `wit` (`QnWit M ρ r μ ζ_m`): let `c`, `i < x` with `o(c) ∈ D`, `v(i) ∈ D`, `i` of the bad shape, `m′ = P_0(i)`, `c` a row-0 ancestor of `m′` or `m′` itself, `o(c) = ψ_s(y)`, `y` with no part below `Ω_{s+1}`, the last summand of `y` equal to `Ω_a` with `a` not a successor, `OHole a`, `holeLev y = μ`, `a = W_i = A`, `¬ V_i < s`, and `Ω_{a[ζ_m]} < Ω_{s+1}`. Then `i` is a bad call at `ζ_m`.
- `vlt`: at a bad call `i` at `ζ_m`, `V_i < A`.
- `kids`: at a bad call `i` at `ζ_m`, every `k` with `o(k) ∈ D` that is a child of a bump child of `i` satisfies `r ≤ k`.
- `window`: at a bad call `i` at `ζ_m`, every summand `q` of `V_i` with `A[ζ_m] ≤ q < A` satisfies `q ◁ A`.

Lean: the fields `wit`, `vlt`, `kids`, `window` of `QnResV3`, `QnWit` (`V3AT1QnInn.lean`); `BadSet`, `BadCall` (`WfBad.lean`); `BadShape1` (`WfQnE2.lean`); `WfQnA19.witness_bad`

## Tree

No children. This lemma is a leaf.

## Points

- The notation and the measured shape of the bad calls are in the parent README.
- `vlt`, `kids`, `window` are vacuous on a matrix without bad calls. `wit` is not: there it says that the hypotheses of `TPLoSXIn` cannot hold. Without bad calls at the seed level `wit` is the only open input of the whole bundle `HQNInputsV3` (besides `HFrameV3`).
- At such a witness, `A[ζ_m] ≤ s ≤ V_i`; if `V_i < A`, the first summand of `V_i` lies in the window and `i` is a bad call (`WfQnA19.win_of_fail`). So without bad calls `wit` says: no witness has `V_i ≥ A`. Candidates with `V_i ≥ A` exist (330 in the capped sample); none of them is a witness (0 witness pairs outside `graftQ1`–`graftQ3` in the 86-set audit). For `c = P_0(i)` this is immediate (the last summand of the argument of `o(P_0 i)` is `Ω_{v(i)}`, and `v(i) = V_i + A = A` forces `V_i < A`); for a proper ancestor `c` it needs the chain from `c` down to `P_0(i)`. Reasoning only, not in Lean.
- Bad calls were found only in `graftQ1`, `graftQ2`, `graftQ3` (173,021 instances over `n = 2, 3`); `vlt`, `kids`, `window` have 0 failures there (the 86-set audit). `wit`: 37,786 witness pairs on the whole of `graftQ1`, `graftQ2`, 0 failures (`../probe_wit_graftQ12_full.log`).
- `wit` is the first half of the closure claim `TPLoSXIn`; the second half (the climb) is proved (`tpLoSXIn_of_wit`). By `WfQnA19.witness_bad`, `wit` follows from `V_i < A` and "row 2 of `i` is nonzero" at the witness, given that `A[ζ_m]` is a single term (`fsD_here`, from `cof br = Ω_{μ+1}`). This reduction is not written in Lean. "Row 2 of `i` is nonzero" was measured at all 10,133 candidates of the capped sample.
- `vlt` cannot be asked at every candidate: false at 330 of 10,133 candidates (parent README). The window condition, or the hypotheses of `wit`, are needed.
- `kids`. With `before` (proved) and `hS3_t1` (`k ≤ r` for `i ≤ r`), `kids` says `k = r`. Measured: `r = i + 2` at every candidate of the capped sample.
- `kids` is false without standardness. The evaluator was run on two non-standard matrices (`bms -s` returns 0 for both): `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,0,0)(5,1,0)(6,1,0)` (`i = 1`, `k = 3`, `r = 4`) and `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(6,1,0)(7,2,0)(8,2,0)` (`i = 6`, `k = 8`, `r = 9`). In both, `i` is a candidate (`v(i) ∈ D`, bad shape, `W_i = o(r)`), its bump grandchild in `D` is `k = r − 1`, and `o(k) = o(r)`, `v(k) = v(r)`. The shape is `k = (a,b,·)`, `r = (a+1,b,·)`, and a child of `r` with row 1 equal to `b + 1`: then `o(k) = ψ_μ(H μ br) = ψ_μ(br) = o(r)`. So a proof of `kids` has to use standardness (it has to exclude `v(k) = v(r)` for a proper ancestor `k` of `r` on the chain of counted children). Not attempted in Lean.
- `vlt`, `window`: statements about the values `V_i = v(P_1 i)` and `A = o(r)`, which come from different parts of the matrix (in the smallest bad call, 24 columns, `V_i` is the last summand of `v` of an earlier column `(1,1,1)` and `A` is `o` of a later `(5,0,0)`). No route is known. `window` is of the same kind as the absorption inputs of `t = 0` (`t0-absorb`).
