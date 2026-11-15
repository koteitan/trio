[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# copy-level-vp

at the level `V′` of a guarded copy column the frame satisfies the condition of `VSmallRAll` (`T2VRACopyVp`, narrowed to `T2VRACopyVp2`)

Status: 🚨 open

## Lemma

`N = M[n]`, `P = M[n − 1]` (`n ≥ 2`, both with `Good3`, `P` with `VSmallRAll`), `V′ = v_N(r + L)`. Let `i ≥ r` be a guarded column of `P` and `CL N (i + L) = Lc ++ c :: R` a frame of its copy in `N`. If `V′` is a level of `i + L` in `N`, then `QVRAt (v_N(i + L)) (Lc.map o_N) (o_N(c)) V′`.

That is: if the frame has a trigger and the high part of the argument of `o_N(c) = ψ_s(y)` is nonzero, every component of `s` at the level `V′` is at most `Ω_s`, at most the state before `c`, or below a component of `v_N(i + L)` at `V′`.

The open statement `T2VRACopyVp2` is this for the columns with `V < v_P(i)`; at `v_P(i) = V` it is proved.

Lean: `T2VRACopyVp`, `t2VRACopyEsc4_of_lev` (`V3ACpFEscLev.lean`); `T2VRACopyVp2`, `qVRAt_sh_ge`, `qVRAt_sh_root`, `copyFrame_VRA_root`, `copyFacts_step`, `t2VRACopyVp_of_2`, `hVp_of_2` (`V3ACpFVpRoot.lean`); `qVRAt_sh_high`, `comps_sh_fwd` (`V3ACpFHigh.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- User: `t2VRACopyEsc4_of_lev`, in the case where the level of the copy column is `V′` itself.
- `V′ = f(V)`. The transport `qVRAt_sh_high` covers the levels `f(u′)` with `u′ > V` and not `u′ = V`: at `u′ = V` a summand of `a − V` (`a = v_P(i)`) with the subscript `V` is not shifted by `sh`, and its components are not visible at the level `V′` in `f(a)`. The other two alternatives of `QVRAt` move as for `u′ > V` (`comps_sh` holds for `u′ = V`).
- Proved at the columns with `v_P(i) = V` (`copyFrame_VRA_root`, `t2VRACopyVp_of_2`; axioms `propext`, `Classical.choice`, `Quot.sound`): there `a = V` has no component at the level `V`, the level `V` is the own level of the column in `P`, and `QVRAt` moves from `V` to `V′` (`qVRAt_sh_ge`: the transport for `u′ ≥ V` when `u′ > V` or `a = V`). `copyFacts_step` gives the copy facts (`CopyFacts`) at a step for arbitrary valuations of `M[n]` and `M[n − 1]`.
- Measured with `../probe_esc4.py` on capped samples of the 79 sets below 100 MB (`../esc4_small_cap600.log`): 41,207 pairs (frame, level `V′`); 2,450 of them have a component of the subscript at the level (12,008 components), none escapes the three bounds. All 2,450 are at columns with `V < v_P(i)`; of the pairs without a component, 18,401 are at columns with `v_P(i) = V` and 20,356 at columns with `V < v_P(i)` (`../esc4b_small_cap600.log`). Smallest example with a component: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,0,0)(4,2,0)(5,3,1)(6,3,1)(7,1,0)(1,1,1)`, `n = 2`, column 5 of `M[1]`, `V = 0`, `V′ = 1`.
- The term test `../term_high.py` includes `u′ = V` (22,938 pairs (tuple, level) with the hypothesis) and found no failure of the transport there; terms with a summand of `a − V` of subscript `V` were not generated on purpose.
- `T2VRACopyVp2` was not attacked.
