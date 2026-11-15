[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-corner-f

the cuts `u` at or above a path level of `r`: the components of `s′` of the form `B + g′` (`QNCornerF2`)

Status: 🚨 open

## Lemma

Case qn (notation of the parent: `V = v(r)`, `B = t2B V ρ Lc`, `s′ = qnS M ρ r L q`). Suppose `B ≠ 0` and every summand of `B` has its level above `v(q)`. Let `u` be a cut with `¬ V < u`, at or above a path level `u_0` of `r` (`PathLvAll M ρ r u_0`, `u_0 ≤ u`). For every `g′ ≠ 0` with `g′ < Ω_{v(q)}` such that `B + g′` is a component of `s′` at `u`:

`B + g′ ≤ Ω_{s′}`, or `B + g′ ≤ d` for a component `d` of `B` at `u`, or `B + g′ ≤ d` for a component `d` of `V` at `u`.

Lean: `QNCornerF2`, `QNNoCorner`, `QNNoCorner.toF`, `qnCornerF_of2` (`V3AQNCorner.lean`); `QNCornerF` (`V3AQNPath.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- It is the same question as `../../../t2-copy-frames/vra-qn-dom/qn-corner-v`, at the cuts above a path level instead of at the path level itself. A component `B + g′` at the cut `u` is also a component at the path level `u_0 ≤ u` (`comps_mono`). So if no component `B + g′` exists at a path level (`QNNoCorner`), both hold (`QNNoCorner.toF`, `QNNoCorner.toV`, `qn_targets_of_noCorner`).
- Measured: no instance on expPt2 (`../qn4_expPt2.log`: `QNCornerF` has 0 instances among 4,068 frames with `Lc ≠ []`). The other sets: `../qn5_*.log`. With 0 instances the bound of the statement is not tested by the sets; what is measured is `QNNoCorner`.
- `B + g′ ≤ Ω_{s′}` cannot hold (`B ≥ Ω_{v(q)} > Ω_{s′}`); it is kept so that the statement follows from the target.
- Proved parts (`V3AQNCorner.lean`): at the level `V` no component has this form (`qn_no_corner_V`), so only the proper path levels are left; a summand of `B` at the level `v(q)` is impossible (`qn_corner_levels`).
- What an instance would be: a subterm `ψ_w(B + g′)` inside `ω^S`, for example a column `d` under an earlier bump child of `q` whose argument starts with exactly the summands of `B`. That is, the first counted children of `d` have the values of `Lc`, the earlier counted children of `r`. Whether a standard matrix in the configuration qn can have it is not known. Grafting a copy of `r` with its children before `q` under a new bump child of `q` gives standard matrices only when `q` is the target of an upgrade (then `q` is not counted and the configuration is C, not qn): `../graft_corner.py`, 695 bases, about 300 standard grafts per variant, none in the configuration qn.
