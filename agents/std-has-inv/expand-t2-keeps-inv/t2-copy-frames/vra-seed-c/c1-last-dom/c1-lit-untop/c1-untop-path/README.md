[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-untop-path

case C1 with `c₀` not topped: `q − 1` is a descendant of `c₀` in `M.take x`, and every link of the row-0 path from `c₀` to `q − 1` that is not a bump link is a counted child (`C1UntopPath`)

Status: 🚨 open

## Lemma

Case C1 (`q = P_0(x) ≠ r`, `q` not the last counted child of `r`, `upg M (x − 1) = none`), `T = M.take x`, `CL_T(r) = Lc ++ [c₀]` with `c₀` not topped in `T`. Then `c₀` is a row-0 ancestor of `q − 1` in `T`, and for every column `p` on the path from `c₀` and its child `a` on the path to `q − 1` with `col a ≠ bump p`, `a` is a counted child of `p` in `T`.

Lean: `C1UntopPath` (`V3C1Keep.lean`), the hypothesis of the top theorems `translation_order_res47`, `translation_surj_res57` (`V3InvK.lean`); used by `c1LitU_of_keep` and, through `c1UntopPath2_of`, by `c1KeepBot_of`.

## Tree

No children. This lemma is a leaf.

## Points

- Grafted (2026-11-20, after the C2 analogue was found false by grafting; `graft_c1dup.py`, log `untop_chain_c1graft.log`): from the 5,794 untopped `c₀` of `std_b`, the subtree of `c₀` copied once or twice before `c₀`, and the subtree of each path column copied before it; 21,240 standard matrices, all still C1 with an untopped `c₀`. In every one `q − 1` ends the chain of last children from `c₀` (chains of length 1 to 6), and every link is counted (40,700) or a bump link (165): 0 failures. A copy of an untopped `c₀` is a counted child of `r`, so the sibling chain of the C2 case does not arise.
- Measured with `../probe_untop_chain.py` (fields `reach` and `link`), 0 failures. On the whole `tmp/top/std_b.pkl` (7,410,825 standard matrices, 5,794 untopped `c₀`; `../untop_chain_std_b.log`): `q − 1` is the end of the chain of last children from `c₀`, with chains of length 1 to 6 (3,313, 1,471, 677, 245, 72, 16 matrices); the 9,722 links are 9,696 counted links and 26 bump links. On the grafted family (219) and on `tmp/claude/expP_t2_C.pkl` (42) every chain has length 1. `std_b` contains only matrices above `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(1,0,0)(0,0,0)`; the region below it was generated separately (`python3 tmp/top/stdgen.py "(0,0,0)(1,1,1)" 10 3 OUT.pkl`: every standard matrix above `(0,0,0)(1,1,1)` of length at most 10, 3,227,924 matrices; not committed): 849 untopped `c₀`, chains of length 1 to 5, 1,373 counted links and no other kind, 0 failures (`../untop_chain_std_low10.log`).
- The third part (field `pathcol`, `../untop_chain_std_b.log`): all 2,837 path columns with `P_1 = r` on `std_b` have row 2 equal to `0`, upgrade to `c₀` and have `v_T = v_T(c₀)`; the other 1,091 have `P_1` on the path. **This third part is proved (2026-11-20, codex task 29, `V3InvK.lean`)** and is no longer in the leaf: from `RowJ` (`rowJ_std`) and the row rule `RowK` "if row 1 of `c` equals row 1 of `P_0(c)`, then row 2 of `c` is at most row 2 of `P_0(c)`", proved for every standard matrix (`rowK_std`, the proof of `rowJ_std` repeated; 41,111,610 columns of `std_b`, 0 failures, `probe_row2_rule.py`, `row2_rule_std_b.log`). The parent `a′` of such an `a` has row 1 `q.1` and row 2 `1`, which at `a′ = c₀` makes `a` the bump child and last child of `c₀`, so `c₀` topped (`c1Path3_of`, `c1UntopPath2_of`).
- Since `q = (q − 1) + 1` is a child of `r` after `c₀`, `q − 1` is then the last column of the subtree of `c₀`, and each step of the path is the last child (`c1_last_on_path`, `V3C1LitChain.lean`).
- Why it may hold: a child `c′` of `r` strictly between `c₀` and `q` is not counted, so it is an upgrade target and topped, and by `UAT` it is upgraded from `c′ − 1`, the last column of the subtree of `c₀`. For a topped `c₀` this happens (case B of `c1Lit_top`, `V3C1Lit.lean`); for an untopped `c₀` it does not occur in the measured sets. A link `p → a` that is neither a bump link nor counted would make `a` an upgrade target and topped; it does not occur either.
- On the second part, measured (`probe_upgtop_subtree.py`; `upgtop_subtree_std_b.log`, `upgtop_subtree_std_low10.log`): an uncounted path link `p → a` would make `a` an upgrade target that is topped, with children, `P_1(a) = p`, row 1 of `a` above that of `p`, and `q − 1` below `a`. The local shape occurs in standard matrices: below such an `a` the row 1 stays `≥ e1(a)` (2,040,032 in `std_b`) or comes down exactly to `e1(P_0(a))` (948,473), and in 7 cases below it, e.g. `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(1,1,0)(2,2,1)(3,2,1)(4,0,0)(3,2,0)(2,2,1)(3,2,1)(4,0,0)` (`a = 11`, row 1 down to 0 at the last column). There it cannot lie on a C1 path (the path columns have row 1 at least `e1(q) ≥ 1`), so a proof has to use the C1 context, not only the shape below `a`.
- Not proved. `std_b` has matrices of length at most 14; hand-built candidates with an uncounted path link (an upgrade target that is topped, below a sibling whose subtree ends with its upgrader) were not standard (`bms -s`), the first failing already at the prefix `(0,0,0)(1,1,1)(2,1,1)(2,1,0)(3,2,1)`. `std_b` has no matrix of case C2 at all, so a longer generated set would be needed to test both further.
