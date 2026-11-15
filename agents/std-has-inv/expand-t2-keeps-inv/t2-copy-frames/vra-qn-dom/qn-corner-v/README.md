[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-corner-v

the path levels of `r`, `Lc ≠ []`: the components of `s′` of the form `B + g′` (`QNCornerV2`)

Status: 🚨 open

## Lemma

Case qn (`CL M r = Lc ++ [q]`, `q ≠ r`; `V = v(r)`, `B = t2B V ρ Lc`, `s′ = qnS M ρ r L q`). Suppose `B ≠ 0` and every summand of `B` has its level above `v(q)`. Let `u` be a path level of `r` (`PathLvAll M ρ r u`) with `¬ V < u`. For every `g′ ≠ 0` with `g′ < Ω_{v(q)}` such that `B + g′` is a component of `s′` at `u`:

`B + g′ ≤ Ω_{s′}`, or `B + g′ ≤ d` for a component `d` of `V` at `u`.

Lean: `QNCornerV2`, `QNNoCorner`, `QNNoCorner.toV`, `qnCornerV_of2` (`V3AQNCorner.lean`); `QNCornerV` (`V3AQNPath.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- It is what is left of `T2VRAQNDom`: every component of `s′` at a level of `r` that is not of this form is proved to satisfy the bound (see the parent).
- Measured: no instance on expPt2 (`../../../t2-seed-frames/qn-dom-f/qn4_expPt2.log`: `QNCornerV` has 0 instances among 4,068 frames with `Lc ≠ []`). The other sets: `../../../t2-seed-frames/qn-dom-f/qn5_*.log`. With 0 instances the bound of the statement is not tested by the sets. What is measured is the stronger statement `QNNoCorner`: at a path level of `r` no component of `s′` has the form `B + g′`.
- If an instance exists in a standard matrix, the bound says that `V` has a component at `u` that is at least `B + g′ > Ω_{v(q)}`, although `V < v(q)`. So `T2VRAQNDom` itself is at risk exactly on such instances: a standard matrix with a component `B + g′` at a path level would be a test of the target, and the sets contain none.
- `B + g′ ≤ Ω_{s′}` cannot hold (`B ≥ Ω_{v(q)} > Ω_{s′}`); it is kept so that the statement follows from the target.
- Proved parts (`V3AQNCorner.lean`): at the level `V` no component has this form (`qn_no_corner_V`, from `VSmallF` of `M` at the frame `(r, Lc, q)`); a summand of `B` at the level `v(q)` is impossible, because then `B + g′` would be larger in size than `ω^S` (`qn_corner_levels`).
- Term-wise the form is possible: `ψ_0(Ω_{Ω_1} + Ω_w)` with `w = ψ_0(Ω_{Ω_1} + Ω_3)` is in standard form and has the component `Ω_{Ω_1} + Ω_3` at the level `0`. So the proof has to use the matrix.
- What an instance would be, and the search by grafting: see `../../../t2-seed-frames/qn-dom-f/qn-corner-f`.
