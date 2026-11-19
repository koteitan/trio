[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-untop-path

case C1 with `c₀` not topped: `q − 1` is a descendant of `c₀` in `M.take x`, and every link of the row-0 path from `c₀` to `q − 1` that is not a bump link is a counted child (`C1UntopPath`)

Status: 🚨 open

## Lemma

Case C1 (`q = P_0(x) ≠ r`, `q` not the last counted child of `r`, `upg M (x − 1) = none`), `T = M.take x`, `CL_T(r) = Lc ++ [c₀]` with `c₀` not topped in `T`. Then `c₀` is a row-0 ancestor of `q − 1` in `T`, and for every column `p` on the path from `c₀` and its child `a` on the path to `q − 1` with `col a ≠ bump p`, `a` is a counted child of `p` in `T`.

Lean: `C1UntopPath`, used by `c1LitU_of_keep` (`V3C1Keep.lean`).

## Tree

No children. This lemma is a leaf.

## Points

- Measured with `../probe_untop_chain.py` (fields `reach` and `link`), 0 failures. On the whole `tmp/top/std_b.pkl` (7,410,825 standard matrices, 5,794 untopped `c₀`; `../untop_chain_std_b.log`): `q − 1` is the end of the chain of last children from `c₀`, with chains of length 1 to 6 (3,313, 1,471, 677, 245, 72, 16 matrices); the 9,722 links are 9,696 counted links and 26 bump links. On the grafted family (219) and on `tmp/claude/expP_t2_C.pkl` (42) every chain has length 1.
- Since `q = (q − 1) + 1` is a child of `r` after `c₀`, `q − 1` is then the last column of the subtree of `c₀`, and each step of the path is the last child (`c1_last_on_path`, `V3C1LitChain.lean`).
- Why it may hold: a child `c′` of `r` strictly between `c₀` and `q` is not counted, so it is an upgrade target and topped, and by `UAT` it is upgraded from `c′ − 1`, the last column of the subtree of `c₀`. For a topped `c₀` this happens (case B of `c1Lit_top`, `V3C1Lit.lean`); for an untopped `c₀` it does not occur in the measured sets. A link `p → a` that is neither a bump link nor counted would make `a` an upgrade target and topped; it does not occur either.
- No proof was attempted.
