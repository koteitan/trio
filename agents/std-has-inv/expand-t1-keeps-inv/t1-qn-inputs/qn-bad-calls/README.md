[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-bad-calls

the facts at a bad call: `V < A`, the bump grandchildren in `D` are at or after `r`, the window summands are `◁ A` (`vlt`, `kids`, `window`)

Status: 🚨 open

## Lemma

At a step of type `t = 1` with `P_0(x) ≠ r`, `A = o(r) = ψ_μ(br)`, `ζ_m = gamS μ br seed m`, for every `m`:

- `vlt`: at a bad call `i` at `ζ_m`, `V_i < A`.
- `kids`: at a bad call `i` at `ζ_m`, every `k` with `o(k) ∈ D` that is a child of a bump child of `i` satisfies `r ≤ k`.
- `window`: at a bad call `i` at `ζ_m`, every summand `q` of `V_i` with `A[ζ_m] ≤ q < A` satisfies `q ◁ A`.

Lean: the fields `vlt`, `kids`, `window` of `QnRes4V3` (`V3AT1QnWit.lean`); `BadSet`, `BadCall` (`WfBad.lean`); `BadShape1` (`WfQnE2.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- The notation and the measured shape of the bad calls are in the parent README.
- All three fields are vacuous on a matrix without bad calls.
- Bad calls were found only in `graftQ1`, `graftQ2`, `graftQ3` (173,021 instances over `n = 2, 3`); `vlt`, `kids`, `window` have 0 failures there (the 86-set audit).
- `vlt` cannot be asked at every candidate: false at 330 of 10,133 candidates (parent README). The window condition is needed (the witness form of the same inequality is `../qn-witness`).
- `kids`. With `before` (proved) and `hS3_t1` (`k ≤ r` for `i ≤ r`), `kids` says `k = r`. Measured: `r = i + 2` at every candidate of the capped sample.
- `kids` is false without standardness. The evaluator was run on two non-standard matrices (`bms -s` returns 0 for both): `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,0,0)(5,1,0)(6,1,0)` (`i = 1`, `k = 3`, `r = 4`) and `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(6,1,0)(7,2,0)(8,2,0)` (`i = 6`, `k = 8`, `r = 9`). In both, `i` is a candidate (`v(i) ∈ D`, bad shape, `W_i = o(r)`), its bump grandchild in `D` is `k = r − 1`, and `o(k) = o(r)`, `v(k) = v(r)`.
- Measured (`probe_por.py`, `probe_por_cap6000.log`, the capped sample, 119,521 sources): `o(P_0(r)) = o(r)` holds at 30,542 sources (smallest: `(0,0,0)(1,1,1)(2,1,0)(3,2,0)(4,2,0)`, `r = 2`). At every one of them: there is no candidate; `r` is the first counted child of `p = P_0(r)`; `r` upgrades to `p`; `P_1(p) = P_0(p)`; row 2 of `p` is 1; `v(r) ≠ 0`. `v(P_0 r) = v(r)` with `r` a later counted child occurs at 1,615 more sources, and there `o(P_0 r) ≠ o(r)`.
- Route candidate for `kids`, from these measurements; not written in Lean, and steps 1–3 are not verified:
  1. `W_i = A` gives `o(k) = A`: `A` is a fixed point of `ω^·` (`seed_fix`), the exponent `1 + (bump terms)` has to be `A`, so there is one nonzero bump term and one summand `o(k)` in it.
  2. If `k < r`, the chain of last counted children from `k` down to `r` consists of triggered frames with the same subscript `μ` and the same argument `br` (`H μ br = br`); the cases "no trigger" and "low part nonzero" would give a last summand of `br` equal to an `o` value of cofinality `ω`, while `cof br = Ω_{μ+1}`.
  3. At the last frame, `o(P_0 r) = o(r)`; by the measured classification `r` upgrades to `p = P_0(r)`, so `P_0(p) = P_1(p)` and `v(P_0 p) < v(p)`: the chain stops at `p`, hence `k = p`.
  4. Then `P_0(p)` is the bump child `j` of `i`, whose row 2 is 1, and an upgrade target has row 2 one above its row-1 parent (`upg_spec`): row 2 of `p` would be 2, against `Z2`.
- `vlt`, `window`: statements about the values `V_i = v(P_1 i)` and `A = o(r)`, which come from different parts of the matrix (in the smallest bad call, 24 columns, `V_i` is the last summand of `v` of an earlier column `(1,1,1)` and `A` is `o` of a later `(5,0,0)`). No route is known. `window` is of the same kind as the absorption inputs of `t = 0` (`t0-absorb`).
