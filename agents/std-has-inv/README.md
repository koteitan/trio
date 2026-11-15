[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# std-has-inv

every standard `M` (`≠ SRO`, `≠ []`) carries the value invariant `Inv3V3`, and `eval(M[n]) < eval(M)`

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

For every standard `M` with `M ≠ SRO` and `M ≠ []` there are `ρ`, `rk` with `Inv3V3 M ρ rk`. For every real expansion (`n ≥ 2`, last column `≠ (0,0,0)`) there are `σ`, `rkN` with `Inv3V3 (M[n]) σ rkN` and `root (M[n]) σ < root M ρ`.

`inv3V3_res30` proves the first sentence from the 17 order residuals. They are the open leaves of this subtree.

Lean: `inv3V3_all`, `ExpOutV3`, `StepCtx3`, `ctx3` (`V3MainV3.lean`), `Inv3V3` (`WfExQ1.lean`), `inv3V3_res30` (`V3InvRes.lean`)

## Tree

- ✅ [base-has-inv](base-has-inv/README.md) — `SRO[n]` has the invariant
- ⬜ [frame-holds](frame-holds/README.md) — the frame fields of the last column and the leaf conditions hold at every standard matrix (`HFrameV3`)
- ⬜ [drop-keeps-inv](drop-keeps-inv/README.md) — the inputs of the drop lemma hold at the last column of every standard matrix (`HDropInputsV3`)
- 🟡 [expand-t0-keeps-inv](expand-t0-keeps-inv/README.md) — the expansion of type `t = 0` keeps the invariant and lowers the value
- 🟡 [expand-t1-keeps-inv](expand-t1-keeps-inv/README.md) — the expansion of type `t = 1` keeps the invariant and lowers the value
- 🟡 [expand-t2-keeps-inv](expand-t2-keeps-inv/README.md) — the expansion of type `t = 2` keeps the invariant and lowers the value

## Points

- The proof is an induction on `Std.exp` (`inv3V3_all`). Its inputs are `HDropV3`, `HFrameV3` and `ExpOutV3 t` for `t = 0, 1, 2`; the children of this directory are these inputs and the base case.
- `M[0]`, `M[1]` and the case of a last column `(0,0,0)` are prefixes of `M`; they are handled by `prefix_inv` (from the drop lemma and the frame lemma).
- The step input is `StepCtx3 M ρ rk`: `M` standard with `Inv3V3`, and the canonical drop valuations of its prefixes. The step output is `ExpOutV3 t`.
- Fields of `Inv3V3`: `cons`, `good` (`Good3`: the values are in standard form and the `o` of counted siblings decrease), `rank`, `vs` (`VSmallF`), `fc` (`FrameClosed`), `fo` (`FrameOT`), `kd`, `td`, `ph` (`PH3cG`), `fc3`, `vra` (`VSmallRAll`), `adsx`, `aus`, `tp1`, `tplosx`, `tp1w`.
- An invariant on the structure of the matrix alone does not give `Good3`: there are non-standard matrices where it fails. The value invariant has to be carried through the induction.
- The earlier bundles `Inv3V` and `Inv3V2` contained false fields. Before adding or changing a field, measure it on all sets, including the extension sets (one more column, grafted shapes, the `t = 2` extensions of the expanded sets). Several fields were true on the basic sets and false there.
- Measurement sets: `tmp/codex/inv3v3_inputs_sets_20261101.json` lists 86 sets (about 19.7 million standard matrices below SRO). The `.pkl` files are not in git.
- Each of the 17 residuals, or an earlier stronger form of it, was measured on these sets with 0 failures. None of them is proved in Lean.
