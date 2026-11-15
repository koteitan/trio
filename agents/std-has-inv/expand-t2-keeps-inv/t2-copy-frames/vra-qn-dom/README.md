[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# vra-qn-dom

case qn: the components of `s′ = v_N(q)` at the levels of `r` (`T2VRAQNDom`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

Case qn (`CL M r = Lc ++ [q]`, `q ≠ r`). Let `V = v(r)`, `B = t2B V ρ Lc`, `s′ = qnS M ρ r L q`. For every level `u` of `r` in `M` (`LevAt M ρ r u`) with `¬ V < u` and every component `g` of `s′` at `u`:

`g ≤ Ω_{s′}`, or `g ≤ B`, or `g ≤ d` for a component `d` of `V` at `u`.

- For `Lc = []` it is proved with no open lemma: `t2VRAQNDom_nil` (`V3AQNPath.lean`).
- For `Lc ≠ []` it is proved from the child below: `t2VRAQNDom_of_corner2`, and in the form of the hypothesis `hQNd` of the top theorem `hQNd_of_corner2` (`V3AQNCorner.lean`).

Lean: `T2VRAQNDom` (`V3T2VRASeed.lean`), `LevAt` (`V3T2VRA.lean`); `qn_levels_lt`, `t2VRAQNDom_nil`, `t2VRAQNDom_of_corner`, `hQNd_of_corner` (`V3AQNPath.lean`); `qn_no_corner_V`, `qn_corner_levels`, `t2VRAQNDom_of_corner2`, `hQNd_of_corner2` (`V3AQNCorner.lean`); `VSmallRU`, `QNVqDom`, `t2VRAQNDom_of_vqDom`, `hQNd_of_vsmallRU` (`V3AQNUntrig.lean`)

## Tree

- 🚨 [qn-corner-v](qn-corner-v/README.md) — the path levels of `r`, `Lc ≠ []`: the components of `s′` of the form `B + g′` (`QNCornerV2`)

## Points

- Fields of the statement and their users. One field. Users: `t2VRASeed_of` (`V3T2VRASeed.lean`), for `VSmallRAll` of `N = M[n]` at the frame `(r, Lc, q)` (through `vra_lift`); and `t2SeedQNDom_ofF` (`V3QNDomF.lean`), which takes the level `u = V` for the second field of `T2SeedQNDom`. In `N` the frame `(r, Lc, q)` rewrites, so the whole statement is needed.
- Method (the details are in `../../t2-seed-frames/qn-dom-f`, which shares the Lean files): `v_M(q) = V + ω^(S+1)`, `o_M(r) = ψ_V(B + Ω_{v(q)})`; every level `u` of `r` is `v(k)` for a column `k` above `r` with `o(k) = ψ_u(B + Ω_{v(q)})`, because `r` and the columns above it are last counted children and a rewriting frame passes a high argument on unchanged; the standard form of `o(k)` bounds every component of `v_M(q)` at `u` by `B + Ω_{v(q)}` (`qn_levels_lt`). A component of `s′ = V + ω^S` is a component of `V`, or a component of `ω^S`, which is a component of `v_M(q)` up to `+1`. Below `B + Ω_{v(q)}` it is `≤ B`, or `≤ Ω_{v(q)}` and then `≤ Ω_{s′}` (a size argument: no subscript of a component of `ω^S` lies in `[s′, v(q))`), or of the form `B + g′` with `B ≠ 0`.
- With `Lc = []`, `B = 0`, and nothing remains.
- With `Lc ≠ []` only the components `B + g′` (`g′ ≠ 0`, `g′ < Ω_{v(q)}`) remain. At the level `V` there is none (`qn_no_corner_V`, by `VSmallF` of `M`). Where one exists, every summand of `B` has its level above `v(q)` (`qn_corner_levels`).
- Measured: see the child. On the 79 sets below 100 MB: 236,479 frames with `Lc = []` (proved) and 7,686 with `Lc ≠ []`; on expPt2: 391,148 and 4,068.
- A second route, not followed: the statement is the conclusion of `VSmallRAll` of `M` at the frame `(r, Lc, q)` for the subscript `v_M(q)`, without the trigger premise (in `M` the frame does not rewrite, because `o_M(q) = Ω_{v(q)}`). `QNVqDom` is that statement, and it gives `T2VRAQNDom` (`t2VRAQNDom_of_vqDom`). `VSmallRU` is the same bound at every frame with no trigger premise; if `Inv3V3` carried it, `hQNd` would follow (`hQNd_of_vsmallRU`). Measured with `../../t2-seed-frames/qn-dom-f/qn7.py`: see the child. Carrying a new field through the induction is a decision for the whole tree.
- A false form: at the levels of `r`, the bound `g ≤ Ω_{s′}` alone for the components of `s′` outside the components of `V` (the target without `g ≤ B`). 6 failures on the 79 sets below 100 MB (`../../t2-seed-frames/qn-dom-f/qn6_small_sets.log`, the counter `S1`). The smallest (20 columns): `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,1,0)(2,1,1)(2,1,1)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,1,0)(2,1,1)(2,1,1)`, with `r` = column 0, `q` = column 12, `V = 0`, `u = 0`, `s′ = ψ_0(Ω_{Ω_1} + 1)`, `g = Ω_{Ω_1} + 1`, `B = Ω_{Ω_{ψ_0(Ω_{Ω_1}+2)}}`. So the alternative `g ≤ B` is needed; with `Lc = []` the form holds (897,235 components, 0 failures; it is what `t2VRAQNDom_nil` proves).
- With `../../t2-seed-frames/qn-dom-f` it gives `T2SeedQNDom`.
