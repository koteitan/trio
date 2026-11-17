[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# shifted-tail

the components of `V′` that occur in `σ(s − V)` but not in the prefix of `V′` kept in `f(s)` are dominated (`VDomTailN`)

Status: 🚨 open

## Lemma

At a copy frame as in `VDomN` (`../README.md`), with `V < a`: let `f(s) = add V′ σ(s − V) = keep(V′, σ(s − V)) + σ(s − V)`, where `keep(V′, X)` is the prefix of the summands of `V′` that `add` keeps. Every component `g` of `V′` at `u` that is a component of `σ(s − V)` at `u` and not a component of `keep(V′, σ(s − V))` satisfies

`g ≤ Ω_{f(s)}`, or `g ≤ σB`, or (`u ≠ f(a)` and `g ≤ σB + Ω_{f(s)}`), or `g ≤ d` for a component `d` of `f(a)` at `u`.

Lean: `VDomTailN`, `VDomP.keep`, `VDomP.add_eq_app_keep`, `vDomN_of_tail`, `vDomTailN_of_N`, `t2VRAK_vDomN_of_tail` (`V3VDomTail.lean`); in the top theorems `translation_order_res34`, `translation_surj_res44` (`V3TopVDom.lean`) as `hVD : T2AtV3 (fun M _ => T2VRAK VDomTailN M)`.

## Tree

No children. This lemma is a leaf.

## Points

- Where it comes from (2026-11-17, codex task 12; checked here): `VDomN` is proved except for these components. The case `a = V` is closed because `f(a) = V′` (`vDomN_self`). For `V < a`, the components of the kept prefix `keep(V′, σ(s − V))` are components of `f(a)`, because `a ≤ s` makes `f(a)` keep at least that prefix (`VDomP.retained_comps`). `VDomTailN` is weaker than `VDomN` (`vDomTailN_of_N`).
- Measured: the premise has no instance on the grafted family. At all 327,803 components with `a ≠ V` that the user reads, the component is in the kept prefix of `f(s)` (`../../../../probe_vdu_src.py`, `vdu_src_graft.log` in `agents/std-has-inv`).
- How such a component could arise in Lean: the third case of `comps_sh_levA` (`V3T2VRAK.lean`), a summand of `V′` met inside a nested subscript `f(t) = add V′ σ(t − V)` for a subscript `t > V` that occurs in `s − V`; or a component of `σ(s − V)` from the other two cases that is equal to a component of `V′`. Measured for the first kind (`../../../../probe_vdu_shape.py`, `vdu_shape_graft.log`): at all 39,246 frames with `V < a`, for every such `t` the prefix of `V′` kept in `f(t)` is a prefix of the one kept in `f(a)`; and `s` starts with `a` (the summands of `a` are a prefix of those of `s`) at 39,183 of them.
- A route: refine the third case of `comps_sh_levA` so that it names the nested subscript `t` and the summand `q` of `keep(V′, σ(t − V))`, prove that the components of the second kind need no bound in the user (they are handled by `KG` and `QVRAt` there), and prove or state the condition "`keep(V′, σ(t − V))` is a prefix of `keep(V′, σ(a − V))`" for the nested `t`.
