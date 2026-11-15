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
- Routes that were tried and do not close it.
  - The standard form of the columns above `r` gives only `g < B + Ω_{v(q)}` at a path level; a component `B + g′` satisfies it.
  - Size: `B + g′` is a component of `ω^S`, so it is smaller in size than `ω^S`. This excludes a summand of `B` at the level `v(q)` and nothing more: a level above `v(q)` can be small in size (for example `Ω_1` against a countable `v(q)`).
  - The fields of `Inv3V3 M` at the rewriting frames of the path (`VSmallRAll`, `FrameClosed`, `PH3cG`, `FC3` at `(P_0(k), k)`) bound the components of the subscript `v(k)` and of the state before `k`, not those of the argument `B + Ω_{v(q)}`. `VSmallF` bounds the components of `v_M(q)`, but only at the level `V`; that is the proved part.
  - The prefixes of `M` and the drop (`StepCtx3.pre`, `DropV3`): in every prefix the frame `(r, Lc, q)` has a child with argument `0`, so it does not rewrite there either.
- The route through a new field (not followed): the statement would follow from `VSmallRU`, the form of `VSmallRAll` without the trigger premise (`V3AQNUntrig.lean`, `hQNd_of_vsmallRU`). Measured with `../../../t2-seed-frames/qn-dom-f/qn7.py` on capped samples: see `../../../t2-seed-frames/qn-dom-f/qn7_small_sets_cap4000.log`.
- A heuristic for why no instance is found (not verified, not a proof): the head of `B` has a level `t_1 > v(q)`, so a component `B + g′` inside `ω^S` needs a column under a bump child of `q` whose `v` equals `t_1`. In the measured matrices a level above `v(q)` inside `ω^S` comes from a tower `(a,b,1)(a+1,b,1)(a+2,b,0)` whose last column upgrades to the next sibling. Repeating this for the copies inside `q` leads to such a tower directly before `q` among the children of `r`; then `q` is the target of an upgrade and is not counted, which is the configuration C, not qn.
- What an instance would be, and the search by grafting: see `../../../t2-seed-frames/qn-dom-f/qn-corner-f`.
