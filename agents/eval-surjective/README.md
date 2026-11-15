[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# eval-surjective

every standard-form term below the limit is `eval(B)` for a standard `B`

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

If `t` is a term in standard form and `t < eval(SRO[n])` for some `n`, then there is a standard `B ≠ SRO` with `eval(B) = t`.

`translation_surj_res39` proves this from the 17 order residuals and one more hypothesis, `WfCofC3.HCntRoot2`.

Lean: `translation_surj_res39` (`V3LBT0B.lean`), `surj_of_evalFSNZ`, `EvalFSNZ` (`WfCof.lean`), `evalFSNZ2_of_parts` (`WfCofL2.lean`), `surj_of_C5` (`WfCofC5.lean`), `desc3_of_order` (`V3SurjLeaves.lean`), `inv3V3_res30` (`V3InvRes.lean`)

## Tree

- 🟡 [right-path](right-path/README.md) — the rightmost path of `eval(A)` follows a path of columns that reaches the last column
- 🟡 [fsd-lower-bound](fsd-lower-bound/README.md) — `fsD(o_A(c), η) ≤ o_{A[n]}(c)` along the path to the last column

Depends on (not a child): [std-has-inv](../std-has-inv/README.md), [eval-order-preserving](../eval-order-preserving/README.md)

## Points

- Method: surjectivity follows from cofinality. `surj_of_evalFSNZ` gives it from `Desc3` and `EvalFSNZ c`: for standard `A` with last column `≠ (0,0,0)`, `fs(eval(A), k) ≤ eval(A[k + c])`. It is used with `c = 2`.
- `EvalFSNZ 2` is assembled from leaves (`evalFSNZ2_of_parts`, `surj_of_C5`). There were 10 leaves on 2026-11-14. The leaves about the path of the value are proved (`right-path`). The leaves about the lower bound of the expanded value are proved for `t = 0` and `t = 1`, and open for `t = 2` (`fsd-lower-bound`).
- `Desc3` is obtained from order preservation (`desc3_of_order`), and `Inv3V3` of every standard matrix from `inv3V3_res30`. So the 17 order residuals are hypotheses here too.
- The top theorem was renamed at each step: `translation_surj_res30L` (10 leaves) … `res36` (4 leaves) → `res37` (`t = 1` proved) → `res38`, `res39` (`t = 0` proved).
