[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-chain-sides

case C2: at every link of the chain from `c₀` down to `q − 1` and at the step of `r` for `c₀`, the step behaves the same in `M` and in `M[n]` (`C2ChainSides`)

Status: 🚨 open

## Lemma

Case C2, `n ≥ 2`, `N = M[n]` with a valuation `σ` (`Cons`, `Good3`), `CL_M(r) = pre ++ [c₀]`, `s′ = qnS`, `a₀ = v_M(q)`. At the links of the chain (`ChainSide`) and at `r` (`RootSide`):
- counted link `a → b` (`CountSide`): `v_M(a) = v_N(a)`, `s′ ≤ v_M(a)`, the earlier counted children keep their `o`, and `StepSide`: the trigger decision at the step of `a` for `b` is the same in `M` and `N`; with a trigger, the low parts of the arguments are both `0` and the arguments satisfy `CutA s′ a₀`, or both nonzero with equal high parts;
- bump link `a → c` with the bump child `j` (`BumpSide`): `v(P_1(a))` is the same in `M` and `N`; the sum of `o` over the children of `j` and the sum `1 + Σ bump terms` over the children of `a` change only in their last summand, keeping a common prefix whose heads have level `≥ s′` (`SumTail`, `Retained`); `omega` of both sums does not switch the low branch of the head argument (`OmegaSide`); `v(P_1(a)) + omega(…)` keeps a common prefix (`Retained`);
- at `r` (`RootSide`): the earlier counted children keep their `o`, the `o_N` of `CL_M(r)` do not increase, and `RootStepSide` (as `StepSide`, with `CutAN` in place of `CutA` when the low parts are `0`).

Lean: `C2ChainSides`, `ChainSide`, `RootSide`, `CountSide`, `BumpSide`, `StepSide`, `RootStepSide`, `SumTail`, `Retained`, `OmegaSide` (`V3C2ChainAsm.lean`, namespace `Ytosk.AC2`); hypothesis `hC2Side` of the top theorems `translation_order_res48`, `translation_surj_res58`.

## Tree

No children. This lemma is a leaf.

## Points

- Measured (2026-11-20; `../probe_chainres.py`, logs `../probe_chainres.log` (`n = 2`), `../probe_chainres_n3.log` (`n = 2, 3`); the 9 C2 sets at hand, 8,133 C2 matrices, 16,266 pairs): every field, 0 failures. Counted links 12,322 (no trigger 8,210; trigger with low parts 0 and a cut 1,646; trigger with nonzero low parts and equal high parts 2,466); bump links 8,384; root steps 16,266 (no trigger 13,100; 1,636 with `CutAN`; 1,530 with equal high parts). In every bump link the head of the sum `G` changes only in its subscript (`../probe_chainside.py`), which is why the switch of `omega_cut_switch_example` does not occur.
- Why it is needed: the cut lemmas of `V3C2Chain.lean` carry `CutA` through one step only when the step takes the same branch in `M` and `N`; the general transport through `omega` is false (`omega_cut_switch_example`).
- Parts that should follow from proved lemmas (not done): `RootSide.earlier` (the earlier counted children of `r` keep their `o` in `N`; the first field of `C2Kids6`, a theorem) and `RootSide.ordered` (with that, `o_N(c₀)` has the subscript of `o_M(c₀)` and an argument that does not grow, `t2C2Kids7_holds`, `V3AQSC2Chain.lean`). Splitting these off would leave the step fields and the bump fields.
- No proof was attempted. The trigger agreement is the main content: in `N` the argument is a cut of the one in `M`, so it is smaller, and the trigger could in principle switch off.
