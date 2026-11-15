[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-dom-f

case qn: the components of `s′ = v_N(q)` are dominated (`T2SeedQNDomF`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

Case qn: `P_0(x) = q ≠ r`, `CL M r = Lc ++ [q]`, `Lc ≠ []`. Let `V = v(r)`, `B = t2B V ρ Lc` (the state before `q`) and `s′ = qnS M ρ r L q` (the new `v` of `q`). For every level `u` with `¬ V < u` and every component `g` of `s′` at `u`:

`g = 0`, or `g ≤ B`, or `g ≤ Ω_{s′}`, or `g ≤ d` for a component `d` of `B` at `u`, or `g ≤ d` for a component `d` of `V` at `u`.

It is proved from the two children below and `qn-corner-v`: `t2SeedQNDomF_of_res3`, and in the form of the field `qnDomF` of `hVF21` of the top theorem `qnDomF_of_res3` (`V3AQNLow.lean`). `hVF21_of_fields` (`V3AQNPath.lean`) puts the field into `hVF21`.

Lean: `T2SeedQNDomF` (`V3QNDomF.lean`), `t2SeedQNDom_ofF`; `t2SeedQNDomF_of_res`, `qnDomF_of_res`, `hVF21_of_fields` (`V3AQNPath.lean`); `t2SeedQNDomF_of_res2`, `qnDomF_of_res2`, `qn_targets_of_noCorner` (`V3AQNCorner.lean`); `t2SeedQNDomF_of_res3`, `qnDomF_of_res3`, `qn_targets_of_noCorner2` (`V3AQNLow.lean`); the term lemmas in `V3AQNTerm.lean`

## Tree

- 🚨 [qn-low-cuts](qn-low-cuts/README.md) — the cuts `u` that are not at or above a level of `r`: the components of `s′` that are not below `Ω_{v(q)}` and are visible at no level of `r` (`QNLowF2`)
- 🚨 [qn-corner-f](qn-corner-f/README.md) — the cuts `u` at or above a path level of `r`: the components of `s′` of the form `B + g′` (`QNCornerF2`)

Depends on (not a child): [qn-corner-v](../../t2-copy-frames/vra-qn-dom/qn-corner-v/README.md) (`QNCornerV2`)

## Points

- Fields of the statement and their users. The statement has one field (a disjunction of five bounds for each cut `u ≤ V` and each component `g`). Its only user is `t2SeedQNDom_ofF` (`V3QNDomF.lean`), which with `T2VRAQNDom` gives `T2SeedQNDom`; that is used by `seed_frames_qn3V3` (`V3SeedVF.lean`) and `seed_frames_qn` (`V3T2SeedFr.lean`) for the frames of the seed columns `r`, `q` of `N = M[n]`: the first field through `frameDom_prefixB` (`FrameDom`, which asks for every cut `u ≤ V`), the second field at the level `V`.
- Notation: `S = 1 +` the bump terms of the children of `q` before `x`, so `s′ = V + ω^S`. A cut is a term `u ≤ V`; `comps u` depends on `u` only through the comparisons with the subscripts that occur. A level of `r` is `V` or a path level (`LevAt`); the path levels are the `v(k)` of the columns `k` above `r` as long as the frames `(P_0(k), k)` rewrite.
- Proved (`V3AQNPath.lean`, axioms `propext`, `Classical.choice`, `Quot.sound`):
  - `qn_vq_eq`: `v_M(q) = V + ω^(S+1)` (`x` is the last bump child of `q`, a leaf, with bump term `1`).
  - `cl_last_of_anc`, `frame_up`, `path_arg`: an ancestor of the last column is the last counted child of its parent; a rewriting frame above it passes the argument on unchanged when all its summands are high. So every level `u` of `r` is `v(k)` for a column `k` with `o(k) = ψ_u(B + Ω_{v(q)})`.
  - `qn_levels_lt`: `o(k)` is in standard form, so every component of `v_M(q)` at a level `u` of `r` is `< B + Ω_{v(q)}`.
  - `qn_omega_comp_lt`, `qn_cases`: a component `g` of `ω^S` at a level of `r` is `≤ B`, or `≤ Ω_{s′}` (when `B = 0`), or of the form `B + g′` with `B ≠ 0`, `g′ ≠ 0`, `g′ < Ω_{v(q)}` (the "corner").
  - `t2SeedQNDomF_of_res`: at a cut `u` at or above a level `u_0` of `r`, `comps u ⊆ comps u_0`, so only the corner remains; at the other cuts a component `g ≤ Ω_{v(q)}` of `ω^S` is `≤ Ω_{s′}`, so only the components not below `Ω_{v(q)}` remain.
- Term lemmas (`V3AQNTerm.lean`, no standard-form hypothesis except for `X`): `ω^X = ψ_s(A)` and `ω^(X+1) = ψ_s(A+1)` (`omega_succ_form`); every term of `[V + ω^X, V + ω^(X+1))` contains the summand `ω^X`, so it is at least as large in size (`size_between_add`); hence for a component `g` of `ω^X`, `g ≤ Ω_{V+ω^(X+1)}` gives `g ≤ Ω_{V+ω^X}` (`le_Om_of_size`); the components of `ω^X` are components of `ω^(X+1)` up to `+1` (`comps_omega_succ`).
- Narrowing of the corner (`V3AQNCorner.lean`): no corner at the level `V` (`qn_no_corner_V`, from `VSmallF` of `M` at the frame `(r, Lc, q)`); where a corner exists, every summand of `B` has its level above `v(q)` (`qn_corner_levels`, by size).
- Narrowing of the low cuts (`V3AQNLow.lean`, `qnLowF_of2`): a component that is also a component of `s′` at a level `u_0` of `r` satisfies `T2VRAQNDom` there, and a component of `V` at `u_0` is a component of `V` at the lower cut. So only the components visible at no level of `r` remain (`QNLowF2`); this is why the lemma depends on `qn-corner-v`. Without this narrowing the lemma follows from `QNCornerF2` and `QNLowF` alone (`t2SeedQNDomF_of_res2`).
- Measured (`qn5.py`, `qn6.py`; the logs `qn4_expPt2.log`, `qn5_small_sets.log`, `qn6_*.log`). The target itself, again: 0 failures. On the 79 sets below 100 MB: 236,479 frames with `Lc = []`, 7,686 frames with `Lc ≠ []`; of the latter 2,822 have a path level, 2,727 have a cut below every level of `r`, and 4,939 have every summand of `B` above `v(q)`. On expPt2: 391,148 and 4,068 frames. The residuals: see the children.
- The first field of the older `T2SeedQNDom` was false. The counterexamples appeared only on the `t = 2` extensions of an expanded set (expPt2), not on the basic sets. Measure any change of this lemma there.
- Failed or closed routes.
  - The drop (`DropV3`, `VSmallNew`, `PV2` at `q`) speaks about `v_{M.take x}(q) = V + ω^{W_T}`. That this is `s′` is not proved; what is proved is `ω^{W_T} ≤ ω^S` in the case `Lc = []` (`qn_take_t1`). Not used.
  - `VSmallRAll` and `FrameClosed` of `M` at the frame `(r, Lc, q)` say nothing: `o_M(q) = Ω_{v(q)}` has argument `0`, so the frame does not rewrite. Only `VSmallF` (level `V`, no trigger) applies there.
  - The standard form of the ancestors gives a bound only at the levels of `r` (where the argument `B + Ω_{v(q)}` is passed on). Below the lowest level the frame above does not rewrite and the bound is by the earlier siblings of the top column of the path, not by `B`.
- Working files (in this directory): `qn1.py` (field by field), `qn2.py` (the hard components), `qn3.py` (the route through the ancestors), `qn4.py`, `qn5.py`, `qn6.py` (the residuals in their Lean forms; `qn6.py` is the current one), `qn7.py` (the untriggered form of `VSmallRAll` at every frame), `graft_corner.py`, `graft2.py` (search for a corner), `qnshow.py` (the values of one matrix), `run_all.sh` (the chain over the 86 sets), and their logs.
