[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-bad-calls

with a bad call at the seed level: the window summands at a bad call are `◁ A` (`window`)

Status: 🚨 open

## Lemma

At a step of type `t = 1` with `P_0(x) ≠ r`, `A = o(r) = ψ_μ(br)`, `ζ_m = gamS μ br seed m`, assume that some column is a bad call at the seed level `ζ_0`. Then for every `m`:

- `window`: at a bad call `i` at `ζ_m`, every summand `q` of `V_i` with `A[ζ_m] ≤ q < A` satisfies `q ◁ A`.

The companion field `vlt` (at a bad call `i` at `ζ_m`, `V_i < A`) is proved: `bad_vlt`.

Lean: the field `window` of `QnBadRes7`, `bad_vlt_seed`, `bad_vlt` (`V3AT1QnVlt.lean`); `BadSet`, `BadCall` (`WfBad.lean`); `BadShape1` (`WfQnE2.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- The notation and the measured shape of the bad calls are in the parent README.
- The field is a statement about a bad call, so it is vacuous without bad calls; a bad call at `ζ_m` is a bad call at the seed (`bad_seed`).
- `vlt` is proved in `V3AT1QnVlt.lean` (green, axioms `propext`, `Classical.choice`, `Quot.sound`) from the invariant field `tplosx`, applied at the column `m = P_0(i)`: the argument of `o(m)` ends with `Ω_a`, `a = v(i) = V_i + A`; the window summand of `V_i` makes the first alternative of `tplosx` fail (`a[seed] ≤ v(m)`), and the second alternative says `a = A`, that is `V_i + A = A`. The proof uses the window only through one summand `q` of `V_i` with `A[seed] ≤ q < A`.
- Bad calls were found only in `graftQ1`, `graftQ2`, `graftQ3` (173,021 instances over `n = 2, 3`); `vlt` and `window` have 0 failures there (the 86-set audit).
- Used by `WfQnA15.resT1B_of` → `WfQnA3.seed_bad_t1` (the `◁` seed at the bad leaves).
- At a bad call, with `QnUpgR` (`../qn-upg-parent`): `i + 1` is the bump child of `i` and `r` is its last child, and `i` is the only `v` call of `D` with bump term `A` (`wcand_grand`, `wcand_unique`). Measured at every bad call of the capped sample: `V_i` is a single summand, it is the only window summand, and `V_i ◁ A`. So the two fields together say: `V_i ◁ A` (given that `V_i` is a single term with `A[ζ_m] ≤ V_i`).
- `vlt` cannot be asked at every candidate: `V_i ≥ A` at 330 of 10,133 candidates of the capped sample (parent README); none of them is a bad call. "Every summand `q < A` of `V_i` is `◁ A`" is false at candidates too (3,183 of 11,786 summands).
- The values `V_i = v(P_1 i)` and `A = o(r)` come from different parts of the matrix. In the smallest bad call (24 columns, parent README; checked with the evaluator): `m′ = P_0(i)` is the column 17 = `(2,1,0)`, it upgrades to its parent `c` = the column 4 = `(1,1,1)`, and `V_i = v(m′) = W_c = o(6)`, where the column 6 = `(3,0,0)` is the bump grandchild of `c`; `A = o(r) = W_i` with `r` = the column 20 = `(5,0,0)`, the bump grandchild of `i`. So `vlt` says `o(6) < o(20)`: it compares the `o` values of two bump grandchildren, of `c` and of `i`, where `i` is a child of a later child of `c`.
- A window summand is not a term of the chain in general (`../probe_win.py`, `../probe_win_graftQ12_full.log`: `graftQ1`, `graftQ2` whole, 33,904 matrices, bad calls at the seed): of 15,352 window summands, 947 are `ζ_1 = A[seed]`, 10,864 lie strictly between `ζ_1` and `ζ_2`, 3,541 strictly between `ζ_2` and `ζ_3`; all have the subscript `μ`. So `window` does not follow from `lhd_diag_seed` (`A[ζ_m] ◁ A`). Smallest case with a summand that is not a chain term: the 24-column matrix of the parent README (`i = 18`, `r = 20`).
- For `window` no proof was attempted and no route is known. It is a statement with `◁` (the components of `q` at every level), of the same kind as the absorption inputs of `t = 0` (`t0-absorb`); the fields of `Inv3V3` that were read for `vlt` (`tplosx`, `adsx`) give comparisons, not `◁`.
