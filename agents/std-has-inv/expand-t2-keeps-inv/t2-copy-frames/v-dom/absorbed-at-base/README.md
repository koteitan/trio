[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# absorbed-at-base

the components of the summands `≥ ε_0` of `V′` that are absorbed at the base of the descent are dominated (`VDomUR3`)

Status: 🚨 open

## Lemma

At a copy frame `(a, Lv)` and a level `u` (as supplied by `T2VRAK`): let `a*` be the base of the descent from `a` (while the head of `a − V` has a subscript `s₀ > V`, replace `a` by `s₀`), and `h = ψ_s(y)` the head of `a* − V` (so `s ≤ V`). A summand `q` of `V′` has `AbsBase V V′ u a* q` if

- `q < h` (`q` is absorbed in `f(a*) = V′ + (a* − V)`),
- `u < s`,
- not (`s = V` and `q` is a summand of `V`).

Then every component `g` of `q` at `u` satisfies `g ≤ Ω_{f(a)}`, or `g ≤ sh V V′ (spArg(a, 0, ΣLv))`, or `g ≤ d` for a component `d` of `f(a)` at `u` (the conclusion of `VDomU`, at `a`), in two cases:

- (A) `q` is a summand of `V` with `AbsBase` (then `s < V`), and `q` is not below `ε_0 = ψ_0(Ω_1)`,
- (B) `P_0(x) ≠ r` at the step (the copy root upgrades), and `q` is the last summand of `V′`, with `AbsBase` and not below `ε_0`.

Lean: `VDomUR3`, `t2VRAK_VDomU_of_R3`, `comps_small` (`V3ACpVSmall.lean`); `VDomUR2`, `t2VRAK_VDomUR_of_2` (`V3ACpVVDom2.lean`); `VDomUR`, `AbsBase`, `desc` (`V3ACpVVDom.lean`). Namespace `Ytosk.ACpV`. In the form of the top theorem: `T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomUR3 M V V' a Lv u) M)`.

## Tree

No children. This lemma is a leaf.

## Points

- It gives `VDomU` (`../README.md`, `t2VRAK_VDomU_of_R3`), and `VDomU` gives it (`vDomUR3_of_vDomU`): it is `VDomU` restricted to the components of the summands in (A) and (B). So the measurements of `VDomU` cover it (0 failures on the 86 sets, `../README.md`). It is not proved.
- A summand below `ε_0` is `ψ_0(b)` with `b < Ω_1`; its components are `≤ b < Ω_1 ≤ Ω_{f(a)}` (`comps_small`). So only the summands `≥ ε_0` are left (`VDomUR3` from `VDomUR2`).
- `VDomUR` is the same for every summand `q` of `V′` with `AbsBase`. `VDomUR2` follows the shape of `V′` (`vP_eq_ctx`, `vx_shape_ctx`): `V = v_M(r)`, and `V′` is `V + 1` or, in the upgrade case, `V + W` with `W = ω^(1 + Σ bump terms of q in M before x)` a single summand. A summand of `V′` is a summand of `V`, or `1` (its only component is `0`, `comps_one`), or `W`.
- False for terms alone: the form with the conclusion at `a*` fails in 12,252 of 1,568,303 random tuples of standard terms of size ≤ 8 (`../term_rec.py`, `../term_rec_rnd8.log`). The proof needs the matrix.
- Measured (`../measure_res.py`): summands with `AbsBase` occur (1,033 instances in 31,630 `t = 2` matrices of the first 11 sets of `../measure_res_small.log`, 88 in 68,970 matrices of the five big sets). In the samples of `../probe5.py` and `../probe6.py` (27 set samples, 3,053 instances in the second) every component of such a `q` at `u` is `0`.
- An instance of the upgrade case with a nonzero component, before the summands below `ε_0` were removed (`../one.py`): `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,2,1)(8,2,0)(6,2,0)(7,3,1)(8,3,1)(9,2,0)(10,3,1)(11,2,0)(7,2,0)(4,2,0)(5,3,1)(6,3,1)(7,2,0)(6,3,1)(7,2,0)(6,3,0)(5,3,1)(6,3,1)(7,2,0)(6,3,1)(7,2,0)(6,3,0)(5,3,1)(6,3,1)`, `r = 25`, `i = 26`, `u = 0`: `r + L` upgrades to `q = 38`, `W = ω`, the head of `a − V` is `ψ_V(…)` and absorbs `W`; the component is `1`. Here `W = ω < ε_0`, so it is not an instance of `VDomUR3`. No instance of (A) with a nonzero component was seen. Instances of `VDomUR3` with a nonzero component have not been looked for separately.
- What the matrix would have to give for (A): `h` is a summand with a subscript strictly between `u` and `V` that some column on the row-1 chain from `r` to `i` (or a column reached by the descent) adds to `V`; `u` is a path level, the `v` of a row-0 ancestor of `i` with rewriting frames down to `i`. For (B): `W` is absorbed by a summand `ψ_V(y)`; when `W = ψ_V(y′)` too (the measured shape of the root edge, `../../kag-prefix/root-edge`), `y′ < y` and the open part is the components of `y′` below the level `V`.
