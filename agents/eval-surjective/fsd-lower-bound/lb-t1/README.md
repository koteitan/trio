[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-t1

the lower bound for `t = 1` (`HEngPath`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

`t = 1`, `N = A[n]`, `η = o_N(x)`: for the calls `c` on the path to `x`, `fsD(o_A(c), η) ≤ o_N(c)`.

`hEngPath_of` proves `HEngPath` from `HDropV3`, `HFrameV3`, `HQRInputsStepV3`, `Inv3V3` of every standard matrix, `Desc3` and `HDiagT1`.

Lean: `hEngPath_of`, `oShapeD_of_oShape`, `translation_surj_res37` (`V3LBT1.lean`)

## Tree

No children. This lemma is a leaf.

Depends on (not a child): [std-has-inv](../../../std-has-inv/README.md)

## Points

- No work is left in this directory. The open hypotheses are leaves of `std-has-inv`, which the top theorem assumes anyway.
- Ingredients: the copy relation `o_{A[n]}(x) = o_{A[n−1]}(r)` (`true_glue_eq`), the shape lemmas `hOS_t1`, `dv_shape`, the leaf value `o_A(x) = Ω_{v(r)+1}` (`o_last_t1`), `not_depX_v_r1`, `hF1_t1`.
- The base is the leaf `x` and gives equality (`η = o_N(x) ≠ 0`).
- The upper bound at the frame of the parent of the leaf, when the parent is `r` (`q = r`), is the comparison `DQC` of `HQRInputsStepV3`. For `n = 2` the upper bound at the leaf comes from the drop lemma.
