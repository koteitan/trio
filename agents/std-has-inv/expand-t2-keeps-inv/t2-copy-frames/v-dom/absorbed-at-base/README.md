[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# absorbed-at-base

the components of the summands `≥ ε_0` of `V′` that are absorbed at the base of the descent are dominated (`VDomUR3`)

Status: 🚨 open

## Lemma

At a copy frame `(a, Lv)` and a level `u` (as supplied by `T2VRAK`): let `a*` be the base of the descent from `a` (while the head of `a − V` has a subscript `s₀ > V`, replace `a` by `s₀`), and `h = ψ_s(y)` the head of `a* − V` (so `s ≤ V`). A summand `q` of `V′` has `AbsBase V V′ u a* q` if

- `q < h` (`q` is absorbed in `f(a*) = V′ + (a* − V)`),
- `u < s`,
- `q` is not a summand of `s`.

Then every component `g` of `q` at `u` satisfies `g ≤ Ω_{f(a)}`, or `g ≤ sh V V′ (spArg(a, 0, ΣLv))`, or `g ≤ d` for a component `d` of `f(a)` at `u` (the conclusion of `VDomU`, at `a`), in two cases:

- (A) `q` is a summand of `V` with `AbsBase` (then `s < V`, because a summand of `V` is a summand of `s` when `s = V`), and `q` is not below `ε_0 = ψ_0(Ω_1)`,
- (B) `P_0(x) ≠ r` at the step (the copy root upgrades), and `q` is the last summand of `V′`, with `AbsBase` and not below `ε_0`.

Lean: `VDomUR3`, `t2VRAK_VDomU_of_R3`, `comps_small` (`V3ACpVSmall.lean`); `VDomUR2`, `t2VRAK_VDomUR_of_2` (`V3ACpVVDom2.lean`); `VDomUR`, `AbsBase`, `desc` (`V3ACpVVDom.lean`). Namespace `Ytosk.ACpV`. In the form of the top theorem: `T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomUR3 M V V' a Lv u) M)`.

## Tree

No children. This lemma is a leaf.

## Points

- It gives `VDomU` (`../README.md`, `t2VRAK_VDomU_of_R3`), and `VDomU` gives it (`vDomUR3_of_vDomU`): it is `VDomU` restricted to the components of the summands in (A) and (B). So the measurements of `VDomU` cover it (0 failures on the 86 sets, `../README.md`). It is not proved.
- A summand below `ε_0` is `ψ_0(b)` with `b < Ω_1`; its components are `≤ b < Ω_1 ≤ Ω_{f(a)}` (`comps_small`). So only the summands `≥ ε_0` are left (`VDomUR3` from `VDomUR2`).
- `VDomUR` is the same for every summand `q` of `V′` with `AbsBase`. `VDomUR2` follows the shape of `V′` (`vP_eq_ctx`, `vx_shape_ctx`): `V = v_M(r)`, and `V′` is `V + 1` or, in the upgrade case, `V + W` with `W = ω^(1 + Σ bump terms of q in M before x)` a single summand. A summand of `V′` is a summand of `V`, or `1` (its only component is `0`, `comps_one`), or `W`.
- False for terms alone: the form with the conclusion at `a*` fails in 12,252 of 1,568,303 random tuples of standard terms of size ≤ 8 (`../term_rec.py`, `../term_rec_rnd8.log`). The proof needs the matrix.
- Measured, the instances of this residual (`../measure_r3.py`, `n = 2, 3`). 79 sets, 2,500 matrices each (`../measure_r3_small.log`, 51,158 `t = 2` matrices): no instance of (A); 24 instances of (B), each with a nonzero component; 0 failures. The summands with `AbsBase` that are below `ε_0`, and so not instances, number 9,342 (9,234 of them are the summand `1` of `V′ = V + 1`). The five big sets, 20,000 matrices each (`../measure_r3_big.log`, 34,471 `t = 2` matrices): no instance of (A) or (B); 18 summands below `ε_0`. The five sets `graft2`, `graft4`, `graft5`, `graftD`, `graftE` in full (`../measure_r3_graft5full.log`, 29,924 `t = 2` matrices): no instance of (A); 51 instances of (B), each with a nonzero component; 0 failures.
- The instances of (B) that were printed (`../show_b.py`, 10 of them): `V = ψ_ω(…)`, `W = ψ_ω(Y)` with `Y = Ω_{ω+1}`, `Ω_{ω+1} + Ω_{ω+1}` or `Ω_{ω+ω} + Ω_{ω+1}`, the level is `u = ω`, the absorbing summand is `ψ_V(…)` (`s = V`), and `a = a*`. The components of `W` at `u` are `Y` and `0`, and `Y ≤ Ω_{f(a)}`. So the content of (B) is a bound for the argument `Y` of the bump summand `W = ω^X`, as in `../../kag-prefix/moving-comps`.
- A form of (B) on `M` alone is false: "every component of `W` at the level `0` is `≤ Ω_{V′}`" fails in 2,174 of the 10,280 steps with `W ≥ ε_0` of a sample (`../probe_wself.py`, `../probe_wself_cap.log`, 22 sets, 6,000 matrices each; smallest: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,0,0)(5,1,1)(6,1,1)(7,1,0)(5,1,0)(6,2,0)(3,2,1)`, `V = 1`, `W = ψ_0(Ω_{Ω_1} + ψ_1(Ω_2))`). So (B) needs its premise (`W` is absorbed at the base, at a level `u` of a copy frame).
- (A) is the same kind of statement as `../../kag-prefix/root-edge`, for a summand added on the row-1 chain from `r` instead of the summand added at the copy root: a summand `ψ_s(y)` with `u < s < V` absorbs a summand `≥ ε_0` of `V`. There, at the levels of the copy frames below `s`, nothing is absorbed in the measured matrices; here no instance was seen.
- What the matrix would have to give for (A): `h` is a summand with a subscript strictly between `u` and `V` that some column on the row-1 chain from `r` to `i` (or a column reached by the descent) adds to `V`; `u` is a path level, the `v` of a row-0 ancestor of `i` with rewriting frames down to `i`. For (B): `W` is absorbed by a summand `ψ_V(y)`; when `W = ψ_V(y′)` too (the measured shape of the root edge, `../../kag-prefix/root-edge`), `y′ < y` and the open part is the components of `y′` below the level `V`.
