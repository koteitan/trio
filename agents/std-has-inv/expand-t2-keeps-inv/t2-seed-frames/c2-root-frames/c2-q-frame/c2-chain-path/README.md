[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-chain-path

case C2: the path from `c₀` down to `q − 1` is made of counted links and bump links in `M` and in `M[n]`, and every link of it takes the same branch in both (`C2ChainPathR2`)

Status: 🚨 open

## Lemma

Case C2, `n ≥ 2`, `N = M[n]` with a valuation `σ` (`Cons`, `Good3`), `s′ = qnS = v_N(q)`, `a₀ = v_M(q)`. Then `CL_M(r) = pre ++ [c₀]` with `c₀ ≠ q − 1`, and there is a derivation `ChainPathS2 … (q − 1) c₀` of the path from `c₀` down to `q − 1` in which every link carries its side condition:
- counted link `a → b` (`CountLink`: `b` is the last counted child of `a` in `M` and in `N`) with `CountSideR2`: `earlier` (the earlier counted children of `a` keep their `o`) and `step` (`StepSide`: the trigger decision at the step of `a` for `b` is the same in `M` and `N`; with a trigger, the low parts of the arguments are both `0` and the arguments satisfy `CutA s′ a₀`, or both nonzero with equal high parts);
- bump link `a → c` (`BumpLink`: the last child `j` of `a` is its bump child, and `c` is the last child of `j`, in `M` and in `N`) with `BumpSideR`: the sum of `o` over the children of `j` and the sum `1 + Σ bump terms` over the children of `a` change only in their last summand and keep a common prefix whose heads have level `≥ s′` (`grandSum`, `bumpSum`: `SumTail`, `Retained`); `omega` of both sums does not switch the low branch of the head argument (`grandOmega`, `bumpOmega`: `OmegaSide`); `v(P_1(a)) + omega(…)` keeps a common prefix (`parentAdd`: `Retained`);
- and at `r`: `RootStepSide` (as `StepSide` at the step of `r` for `c₀`, with `CutAN` in place of `CutA`).

Lean: `C2ChainPathR2`, `ChainPathS2`, `CountSideR2` (`V3C2Level.lean`); `BumpSideR` (`V3C2CountSide.lean`); `CountLink`, `BumpLink`, `StepSide`, `RootStepSide`, `SumTail`, `Retained`, `OmegaSide` (`V3C2ChainAsm.lean`); namespace `Ytosk.AC2`. Hypothesis `hC2PathR2` of the top theorems `translation_order_res53`, `translation_surj_res63` (`V3C2Level.lean`).

## Tree

No children. This lemma is a leaf.

## Points

- **Why this form (2026-11-20).** It replaces the two leaves `C2ChainShape` (the path) and `C2ChainSides` (the side conditions) of codex task 34. `C2ChainSides` was false: its field `ChainSide.counted` asked `CountSide` at every counted link `a → b` with `c₀` above `a` and `b` above `q − 1`, and this includes the link `j → c` out of the middle column `j` of a bump link `a → j → c` (`c` is the last counted child of `j`). There the field `level` (`s′ ≤ v_M(j)`) fails, in all 8,384 such links of the 9 C2 sets (`probe_allcount.py`, `probe_allcount.log`). Smallest example: the standard matrix `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(4,2,1)`, `n = 2`, `r = 8`, `q = 12`, `c₀ = 9`, path `9 → 10 → 11 = q − 1`; `10` is the bump child of `9`, `CL_M(10) = CL_N(10) = [11]`, `v_M(10) = ω·2 < s′ = Ω_ω`. So the top theorems `res48`–`res51` had a false hypothesis. The consumer (`ChainPath.cut`) reads only the links of the derivation, so the restated leaf puts the side conditions on those links: `ChainPathS`, `ChainPathS.cut`, `C2ChainPathR`, `c2QCutB_of_pathR` (codex task 38, `V3C2PathSide.lean`; top theorems `res52`, `res62`).
- **Fields proved (2026-11-20, codex tasks 36, 37, 39; checked here, axioms `propext`, `Classical.choice`, `Quot.sound`).**
  - At `r`, the earlier counted children keep their `o`, and the `o_N` of `CL_M(r)` do not increase: from `C2Kids` (`chain_hK hK6_holds`), which gives `CL_N(r) = CL_M(r) ++ [q]` and the agreement, with the order of `CL_N(r)` (`rootSide_of_step`, `V3C2RootSide.lean`).
  - At a counted link, `v_M(a) = v_N(a)`; at a bump link, `v(P_1(a))` is the same in `M` and `N`: from the chain invariant `c2_chain`, `C_dep_agree` and `cl_nil_of_topped` (`count_v_same`, `chain_base_same`, `V3C2CountSide.lean`); the lists of earlier counted children are the same (`count_prefix_same`).
  - At a counted link, `s′ ≤ v_M(a)`: `v_M(c₀) ≤ v_M(a)` at every column of the path that is not a bump child (`anchor_le_nonbump`: if `P_1(a) = r`, then row 2 of `a` is `0`, `upg(a) = c₀` and `v(a) = v(c₀)`; otherwise induction to `P_1(a)`), `v_M(q) ≤ v_M(c₀)` (`c0_v_ge_q`, along the siblings with `HSibColV3`), and `qnS < v_M(q)` (`qn_vqlt`) (`V3C2Level.lean`). Measured first (`probe_level.py`, `probe_level.log`): the counted sources `a ≠ c₀` have `P_1(a) = r` (2,794) or `P_1(a)` a counted source on the path (1,646), never a bump middle; `v_M(q) = v_M(q − 1)`, `v_M(c₀) ≥ v_M(q)` in all 16,266 pairs.
- **Measured** (`../probe_chainres.py` reads exactly this derivation: it splits the path into counted links and bump links; logs `../probe_chainres.log` (`n = 2`), `../probe_chainres_n3.log` (`n = 2, 3`); 8,133 C2 matrices of the 9 sets, 16,266 pairs): every pair has the shape, and every field has 0 failures. Counted links 12,322 (no trigger 8,210; trigger with low parts 0 and a cut 1,646; trigger with nonzero low parts and equal high parts 2,466); bump links 8,384; root steps 16,266 (no trigger 13,100; 1,636 with `CutAN`; 1,530 with equal high parts). In every bump link the head of the sum `G` changes only in its subscript (`../probe_chainside.py`), which is why the switch of `omega_cut_switch_example` does not occur.
- Why the side conditions are needed: the cut lemmas of `V3C2Chain.lean` carry `CutA` through one step only when the step takes the same branch in `M` and `N`; the general transport through `omega` is false (`omega_cut_switch_example`).
- Left: `earlier` at counted links (codex task 40), then `step`, the bump fields and `RootStepSide`. The trigger agreement is the main content: in `N` the argument is a cut of the one in `M`, so it is smaller, and the trigger could in principle switch off.
- It is the C2 analogue of [c1-untop-path](../../../../t2-copy-frames/vra-seed-c/c1-last-dom/c1-lit-untop/c1-untop-path/README.md) (C1, untopped `c₀`), and it also asks the shape in `N`.
