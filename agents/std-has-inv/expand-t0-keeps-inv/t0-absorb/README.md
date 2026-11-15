[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t0-absorb

the absorption input of `t = 0` (`T0AbsWU`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

At a step of type `t = 0`, for every `n ≥ 2` and every valuation `σ` of `N = M[n]`:

- `AbsWNxU M N r ρ σ`: at every bump-type column `i < r` (rows 1 and 2 nonzero), the absorption `AbsAt M N i` holds, or the matrix has the bad shape `BadAbsShape`, or it has the upgrade shape `UpgAbsShape`,
- `NotBumpKidXU M N r ρ σ`: the parent of a bad column is not a bump child.

`AbsAt M N i`: every summand `q` of `v(P_1 i)` with `ω² ≤ q` and `W_N(i) ≤ q < W_M(i)` satisfies `q ◁ W_M(i)` (`W` = the bump term `bumpW`).

The hypothesis `hAbsU` of `translation_order_res30`, in exactly its form, is proved from the two open children (`hAbsU_of_mono_weak`); the second field is proved outright.

Lean: `T0AbsWU` (`V3T0AbsUpg.lean`), `AbsWNxU`, `NotBumpKidXU`, `UpgAbsShape`, `BdXU` (`V3AbsUpgShape.lean`), `AbsAt`, `BadAbsShape` (`WfAbsWEta.lean`), `AbsDropAt`, `absAt_of_drop_mono`, `t0AbsWU_of`, `hAbsU_of` (`V3AT0Abs.lean`), `hAbsU_of_oMono` (`V3AT0BumpMono.lean`), `hAbsU_of2` (`V3AT0AbsWeak.lean`), `notBumpKidXU_struct`, `hAbsU_of_mono_weak`, `hAbsU_of3` (`V3AT0NotBump.lean`)

## Tree

- 🚨 [bump-mono](bump-mono/README.md) — the bump term of a bump-type column before `r` grows from `M.take x` to `M[n]` (`T0BumpMono`)
- 🚨 [abs-weak](abs-weak/README.md) — at a column where the drop-side absorption fails: `AbsAt` in `M[n]` or one of the two shapes (`T0AbsWeakRes`)
- ✅ [not-bump-kid](not-bump-kid/README.md) — the parent of a bad column is not a bump child (`NotBumpKidXU`, `notBumpKidXU_struct`)

## Points

- Fields and the places that use them. Field 1 (`AbsWNxU`) becomes, through `bdxu_absX`, the hypothesis `hAbsX` (`AbsAt` or the bad set `BdXU`) of the dependency engines `t0_dep_lhdU` (`V3T0DepAbsU.lean`) and `t0_dep_otSU0` (`V3T0DepAbsUOT.lean`); they are called in `t0_coreG2U` (`V3T0CoreAbsU.lean`), `t0_otdG2U` (`V3T0OTDAbsU.lean`), `t0_otdG2U0` (`V3T0OTDAbsU0.lean`). Field 2 (`NotBumpKidXU`) is their hypothesis `hBdK`, used where a bad column is a child of a bump child.
- The present form was measured on all 86 sets by `tmp/codex/inv3v3_upg_inputs_audit_20261103.py` (exact `◁`, `n = 2, 3`): 5,399,094 steps, 42,297,198 column cases; `AbsAt` holds in 42,297,196; in the 2 others `BadAbsShape` holds; `UpgAbsShape` is never needed at `t = 0`; `NotBumpKidXU` has 2 cases, both hold.
- Method of the reduction (`V3AT0Abs.lean`). `T = M.take x`, valuation `τ`. The drop-side absorption `AbsDropAt M x ρ τ i`: every summand `q` of `v(P_1 i)` with `W_T(i) ≤ q < W_M(i)` satisfies `q ◁ W_M(i)`. If `W_T(i) ≤ W_N(i)`, the window `[W_N, W_M)` of `AbsAt` lies inside the drop-side window `[W_T, W_M)`, so `AbsDropAt` gives `AbsAt M N i` (`absAt_of_drop_mono`). What is left is the monotonicity (`bump-mono`) and the columns where `AbsDropAt` fails (`abs-weak`). The second field `NotBumpKidXU` follows from the structure of a standard matrix (`not-bump-kid`).
- Measured (`absorb.py`, the 79 sets below 100 MB, at most 10,000 matrices each, 534,616 matrices, 112,654 steps, `n = 2, 3`, exact `◁`; log `absorb_cap10000.log`; an earlier run with at most 3,000 matrices of 16 sets is `absorb_cap3000.log`): `W_T(i) ≤ W_N(i)` in all 2,449,888 column instances; the drop-side window is nonempty at 54 columns and `AbsDropAt` fails at 23 of them; the window of `AbsAt` is nonempty in 4 instances (2 at a seed column of `t0-seeds`, where `AbsAt` holds; 2 others, where `AbsAt` fails and `BadAbsShape` holds).
- The strong forms are false on standard matrices: the strong absorption `BumpAbsLo`, the strong absorption at an upgrade `T0UpgAbsV2` (failures in the generated sets `std_a` and `std_b`; the false shape is `r = x − 1`), and `AbsWN` at every column before `r` (39 columns, `V3T0AbsFalse.lean`). The present form has the alternatives "bad shape" and "upgrade shape".
- The same pair `AbsWNxU`, `NotBumpKidXU` appears at `t = 2` (`expand-t2-keeps-inv/t2-below`). The lemmas `AbsDropAt`, `absAt_of_drop_mono` and `bumpW_prefix_le` (`V3AT0SeedMono.lean`) do not depend on the type of the step.
- In the earlier chain the absorption of `t = 0` was obtained in the same way from the drop side (`absWN_take_t0`) and from the residual `HBumpExt` (`V3BumpExt.lean`: the bump term grows along the prefixes of a standard matrix); `T0BumpMono` is its instance for `M.take x` and `M[n]`.
- Check of the forms for the assembly: `../t0-seeds/draft_check_forms.lean` (green) applies `translation_order_res30` to `hAbsU_of3 hDI hm hw` with `hm : T0AtV3 T0BumpMono`, `hw : T0AtV3 T0AbsWeakRes2`.
