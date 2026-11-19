[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-lit-untop

case C1 with `c₀` not topped: the components of `qnS` at the levels of `r` in `M.take x` are components of `V` or of `X₁` (`C1LitU`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

Case C1, `T = M.take x`, `CL_T(r) = Lc ++ [c₀]` with `c₀` not topped in `T`, `V = v_M(r)`, `X₁ = t2X1 M r L τ`. For every level `u` of `r` in `T` with `u ≤ V` and every component `g` of `qnS` at `u`: `g` is a component of `V` at `u` or a component of `X₁` at `u`.

Lean: `C1LitU`, `c1LitU_of_keep` (`V3C1Keep.lean`); the lemmas `comps_step_of_arg`, `c1_arg_last_step`, `c1_upg_pred`, `c1_path_v_bound` (`V3C1Chain.lean`), `bump_link_comps` (`V3C1BumpLink.lean`), `bump_link_v` (`V3C1Keep.lean`), `c1_last_on_path` (`V3C1LitChain.lean`). The whole statement for all `c₀` is `C1Lit` (`V3ACpFSeedCLit.lean`).

## Tree

- 🚨 [c1-untop-path](c1-untop-path/README.md) — case C1 with `c₀` not topped: `q − 1` is a descendant of `c₀` in `M.take x`, and every link of the row-0 path from `c₀` to `q − 1` that is not a bump link is a counted child (`C1UntopPath`)
- ✅ [c1-keep](c1-keep/README.md) — case C1 with `c₀` not topped: at a counted link `p → a` of the path from `c₀` to `q − 1` with `a = q − 1` or with a bump child as the last child of `a`, `o_T(a)` is a summand of the argument of `o_T(p)` (`C1Keep`)

## Points

- **Reduced (2026-11-20, codex tasks 23–26; checked here; axioms `propext`, `Classical.choice`, `Quot.sound`)**: `c1LitU_of_keep` proves `C1LitU` from `C1UntopPath` and `C1Keep`. Write `qnS = V + W`. Along the path from `q − 1` up to `c₀` it carries, for every component `g` of `W` at `u`: `g` is a component of the argument of `o_T(a)`, or of `v_T(a)` when `a = q − 1` or the last child of `a` is a bump child.
  - At `q − 1`: `upg M (q − 1) = q` in every C1 frame (`c1_upg_pred`), so `v_T(q − 1) = qnS`.
  - A counted link `p → a` (`c1_arg_last_step`: the argument of `o_T(p)` is a step of `spArg` after its last counted child): a component of the argument of `o_T(a)` survives the step (`comps_step_of_arg`); a component of `v_T(a)` survives because `o_T(a)` is kept (`C1Keep`).
  - A bump link `a → b → c`: a component of `o_T(c)` is a component of the bump term of `b` in `v_T(a)` (`bump_link_v`).
  - The levels: on the path `v_T(a)` is not below a level `u ≤ V` (`c1_path_v_bound`).
  - At `c₀` the last child is not a bump child, so the component is in the argument of `o_T(c₀)`, and the last step of `X₁` keeps it (`comps_step_of_arg`).
  The top theorems `translation_order_res44`, `translation_surj_res54` (`V3C1Keep.lean`) take `C1UntopPath` and `C1Keep` in place of `C1LitU`. Then `C1Keep` is proved from `C1UntopPath2` (codex tasks 27, 28, [c1-keep](c1-keep/README.md)): top theorems `translation_order_res46`, `translation_surj_res56` (`V3C1KeepBot2.lean`). The third part of `C1UntopPath2` is proved from `RowJ` and the new row rule `RowK` (codex task 29, [c1-untop-path](c1-untop-path/README.md)): top theorems `translation_order_res47`, `translation_surj_res57` (`V3InvK.lean`), with `C1UntopPath` as the only leaf.
- **The route of 2026-11-19 is false**: `C1UntopShape` (`q − 1` is the last child of `c₀`, counted, and upgrades to `q`; codex task 21, `V3TopC1U.lean`). At the standard matrix `(0,0,0)(1,1,1)(2,1,1)(2,1,0)(3,1,0)(1,1,1)(2,1,1)` (below SRO; C1 with `r = 0`, `q = 5`, `c₀ = 1`) the path is `c₀ = 1 → 3 → 4 = q − 1`. On the whole `tmp/top/std_b.pkl` it fails at 2,481 of the 5,794 untopped `c₀` (the paths of length at least 2); the 261 instances of the earlier sets all have length 1. Its third part, `upg M (q − 1) = q`, holds in every C1 frame (`c1_upg_pred`). On 2026-11-20 the top theorems went back to `C1LitU` (`translation_order_res43`, `translation_surj_res53`, `V3TopC1LU.lean`) before the present reduction.
- Two more forms are false on `std_b` and are not used: every link of the path is counted (26 bump links, e.g. `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(1,1,1)(2,1,1)`, path `4 → 6 → 7 → 8 → 9` with `8 = bump 7`); `X₁` has the summand `o_T(c₀)` (fails at 44: the last step of `X₁` triggers and the low part of the argument of `o_T(c₀)` is `0`).
- A route not used: the general fact `HLastKid` (for every standard matrix, a component of the last child `b` of `a`, `b` not the bump child, at a level `u ≤ v(a)` is a component of `o(a)`; `probe_lastkid.py`, `lastkid_all_levels_std_b.log`: 0 failures at all 46,448,000 such pairs of `std_b`, at every level `u ≤ v(a)` (the levels `0` and the subscripts in `o(a)`, `o(b)` cover all); `lastkid_std_b.log`, the first version with the levels `0` and `v(c)`, gives the same counts). With `C1UntopEnd` it carries the components to `o_T(a)` for every path column (`c1_path_comps`, `V3C1LitChain.lean`), but not into the argument of `o_T(c₀)`, which the last step of `X₁` needs: "every component of `o_T(l₁)` is in the argument of `o_T(c₀)`" fails at 806 of the 5,794 untopped `c₀`.
- Measured with `probe_untop_chain.py` (the fields of the two leaves and of the carried statement: 0 failures; logs `untop_chain_*.log`): the whole `std_b` (5,794 untopped `c₀`), the grafted family (219), `tmp/claude/expP_t2_C.pkl` (42); `tmp/claude/ext1x_t2.pkl` has no untopped `c₀`. `C1LitU` holds at all 11,769 + 86 + 8 components of `W`.
