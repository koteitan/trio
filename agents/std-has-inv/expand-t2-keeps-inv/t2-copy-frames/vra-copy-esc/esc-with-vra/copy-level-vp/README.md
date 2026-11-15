[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# copy-level-vp

at the level `V′` of a guarded copy column the frame satisfies the condition of `VSmallRAll` (`T2VRACopyVp`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

`N = M[n]`, `P = M[n − 1]` (`n ≥ 2`, both with `Good3`, `P` with `VSmallRAll`), `V′ = v_N(r + L)`. Let `i ≥ r` be a guarded column of `P` and `CL N (i + L) = Lc ++ c :: R` a frame of its copy in `N`. If `V′` is a level of `i + L` in `N`, then `QVRAt (v_N(i + L)) (Lc.map o_N) (o_N(c)) V′`.

That is: if the frame has a trigger and the high part of the argument of `o_N(c) = ψ_s(y)` is nonzero, every component of `s` at the level `V′` is at most `Ω_s`, at most the state before `c`, or below a component of `v_N(i + L)` at `V′`.

Lean: `T2VRACopyVp` (`V3ACpFEscLev.lean`); `compsAN_sh_fwdVp`, `comps_sh_backVp`, `qVRAt_sh_Vp`, `copyFrame_VRA_Vp`, `t2VRACopyVp_of_lev3` (`V3ACpFVpKG.lean`); the case `v_P(i) = V`: `qVRAt_sh_ge`, `copyFrame_VRA_root`, `copyFacts_step`, `T2VRACopyVp2`, `t2VRACopyVp_of_2` (`V3ACpFVpRoot.lean`)

## Tree

No children. This lemma is a leaf.

Depends on (not a child): [copy-levels](../copy-levels/README.md), [kag-prefix](../../../kag-prefix/README.md)

## Points

- Proved in Lean from `T2VRACopyLev3` (copy-levels) and `T2VRAK KG2T` (the second field of `KAG2`, kag-prefix): `t2VRACopyVp_of_lev3` (axioms `propext`, `Classical.choice`, `Quot.sound`). The level `V′` can only fall in the third case of `T2VRACopyLev3`, which says that `V` is a level of the source column; `T2VRAK KG2T` then gives `KG2T` at the level `V`.
- The term lemma (`qVRAt_sh_Vp`, axioms `propext`, `Quot.sound`): for standard `V < V′` and a standard `a ≥ V`, `KG2T V V′ a Lv cv V` gives `QVRAt (f a) (sh Lv) (sh cv) V′`. No `QVRAt` of the source frame is used.
  - At the level `V′ = f(V)` the components of `f(s) = V′ + sh(s − V)` are exactly the images of the components of `s − V` at moving positions (under subscripts `> V` only): a subscript `≤ V` is not shifted and lies below `V′` (`comps_sh_backVp`).
  - A moving component goes to a component at the level `V′` (`compsAN_sh_fwdVp`), so "below a moving component of `a − V`" goes to "below a component of `f(a)` at `V′`".
- The user `t2VRACopyEsc4_of_lev3` does not go through `T2VRACopyVp`: it applies `copyFrame_VRA_Vp` directly. This directory records the statement and the two partial proofs.
- An earlier partial proof (`V3ACpFVpRoot.lean`): at the columns with `v_P(i) = V` the statement holds with no hypothesis on `KG2T` (`copyFrame_VRA_root`; `a = V` has no component at the level `V`). `copyFacts_step` gives the copy facts (`CopyFacts`) at a step for arbitrary valuations of `M[n]` and `M[n − 1]`.
- Measured with `../probe_esc4.py` on capped samples of the 79 sets below 100 MB (`../esc4_small_cap600.log`): 41,207 pairs (frame, level `V′`); 2,450 of them have a component of the subscript at the level (12,008 components), none escapes the three bounds. All 2,450 are at columns with `V < v_P(i)`; of the pairs without a component, 18,401 are at columns with `v_P(i) = V` and 20,356 at columns with `V < v_P(i)`. Smallest example with a component: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,0,0)(4,2,0)(5,3,1)(6,3,1)(7,1,0)(1,1,1)`, `n = 2`, column 5 of `M[1]`, `V = 0`, `V′ = 1`.
