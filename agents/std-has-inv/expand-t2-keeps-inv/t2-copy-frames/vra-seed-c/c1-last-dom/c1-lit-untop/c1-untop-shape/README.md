[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-untop-shape

case C1 with `c₀` not topped: `q − 1` is the last child of `c₀` in `M.take x`, it is counted, and it upgrades to `q` (`C1UntopShape`)

Status: 🚨 open

## Lemma

Case C1 (`q = P_0(x) ≠ r`, `q` not the last counted child of `r`, `upg M (x − 1) = none`), `T = M.take x`. If `CL_T(r) = Lc ++ [c₀]` and `c₀` is not topped in `T`, then `q − 1 ∈ CL_T(c₀)`, every child of `c₀` in `T` is `≤ q − 1`, and `upg M (q − 1) = some q`.

Lean: `C1UntopShape`, used by `c1LitU_of`, `c1Lit_of2` and the top theorems `translation_order_res41`, `translation_surj_res51` (`V3TopC1U.lean`).

## Tree

No children. This lemma is a leaf.

## Points

- Measured as stated (`../../probe_untop_shape.py`, `../../untop_shape_*.log`): it holds at all 261 untopped `c₀` of the C1 matrices of `tmp/claude/expP_t2_C.pkl` (42) and the grafted family (219); `ext1x_t2` has none. On the whole `tmp/claude/expP_t2.pkl` the same 42 (`../../untop_shape_expP_t2.log`). In the topped case the column that upgrades to `q` is also `q − 1` (`../../probe_c1src.py`), and there `upg M (q − 1) = some q` is proved (`V3DecPSplit.lean`, from `no_anc_upg` with the topped `c₀`).
- No proof was attempted.
