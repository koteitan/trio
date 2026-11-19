[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-keep

case C1 with `c₀` not topped: at a counted link `p → a` of the path from `c₀` to `q − 1` with `a = q − 1` or with a bump child as the last child of `a`, `o_T(a)` is a summand of the argument of `o_T(p)` (`C1Keep`)

Status: ✅ proved

## Lemma

Case C1, `T = M.take x`, `τ` a valuation of `T`, `CL_T(r) = Lc ++ [c₀]` with `c₀` not topped. For every column `p` on the row-0 path from `c₀` and its child `a` on the path to `q − 1` with `col a ≠ bump p`: if `a = q − 1`, or the last child of `a` in `T` is a bump child, then `o_T(a)` is a summand of `argT T τ p`, the argument of `o_T(p)`. That is, the step of `spArg` at `p` for its last counted child `a` does not drop `o_T(a)`: it does not trigger, or the low part of the argument of `o_T(a)` is not `0`.

Lean: `C1Keep`, used by `c1LitU_of_keep` (`V3C1Keep.lean`). Proved: `c1Keep_of` (`V3C1KeepBot.lean`) from `C1UntopPath`, decP and `C1KeepBot`, and `c1KeepBot_of` (`V3C1KeepBot2.lean`) from `C1UntopPath2` and decP.

## Tree

No children. This lemma is a leaf.

## Points

- **Proved (2026-11-20, codex tasks 27, 28; checked here; axioms `propext`, `Classical.choice`, `Quot.sound`)**, from the shape leaf `C1UntopPath2` ([c1-untop-path](../c1-untop-path/README.md)) and decP (from `HSibColV3`, a hypothesis of the top theorems).
  - Bump case (the last child of `a` is a bump child): `a` is topped, so `CL_T(a) = []` (`cl_nil_of_topped`), its argument is `0`, and the step at `p` cannot trigger (it needs `B < 0`); so `o_T(a)` is the last summand.
  - Case `a = q − 1`: `qnS < v_T(p)` makes the step at `p` not trigger. At `p = c₀` this is decP. At `p ≠ c₀` it is `C1KeepBot`, proved by `v_T(c₀) ≤ v_T(a)` along the path (`anchor_le`): a path column with `P_1(a) = r` and row 2 not `1` upgrades to `c₀` (the only ancestor with the column `(e0(r) + 1, e1(a), 1)`), so `v_T(a) = v_T(c₀)`; any other path column has `P_1(a)` on the path and `v_T(P_1(a)) ≤ v_T(a)`.
  - The top theorems `translation_order_res46`, `translation_surj_res56` (`V3C1KeepBot2.lean`) take only `C1UntopPath2`.
- Measured with `../probe_untop_chain.py` (field `keep`), 0 failures: on the whole `tmp/top/std_b.pkl`, 5,794 links with `a = q − 1` and 26 with a bump child as the last child of `a` (`../untop_chain_std_b.log`); 219 on the grafted family and 42 on `tmp/claude/expP_t2_C.pkl`, all with `a = q − 1`.
- Why it is needed: at these links the components of `W` sit in the subscript `v_T(a)` (at `q − 1` because `v_T(q − 1) = qnS`; above a bump child because its bump term is a summand of `v_T(a)`, `bump_link_v`). A step that triggers with the low part `0` keeps only the argument (`H s y = y`), so the subscript would be lost. At the other links the components sit in the argument and `comps_step_of_arg` carries them without any condition.
- For `a = q − 1` it follows from `qnS < v_T(p)` (then the step does not trigger), which holds at all 5,794 (field `bottom`). When `c₀` is the parent of `q − 1` this is decP of the untopped case, proved from `HSibColV3`, a hypothesis of the top theorems (`decPUntop_of_R`, `V3DecPUntopA.lean`; used in `c1LitU_of`).
- The same keep fails in general: at `c₀` itself, with `l₁` the last counted child, `o_T(l₁)` is not a summand of the argument of `o_T(c₀)` at 806 of the 5,794 (a trigger with the low part `0`); there the components of `W` are in the argument of `o_T(l₁)` and are carried anyway.
