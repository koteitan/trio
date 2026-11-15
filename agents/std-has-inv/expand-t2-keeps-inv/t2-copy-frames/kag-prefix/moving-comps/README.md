[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# moving-comps

the components at the moving positions of `s − V` are dominated (`KG2`, the second field unchanged)

Status: 🚨 open

## Lemma

At a copy frame `(a, Lv, cv)` and a level `u` (as supplied by `T2VRAK`): if `cv = ψ_s(y)` and `V < s`, every `g ∈ compsAN V u n (s − V)` satisfies `g ≤ Ω_s`, or `g ≤ spArg(a, 0, ΣLv)`, or `g ≤ d` for some `d ∈ compsAN V u m (a − V)`.

`compsAN V u n t` are the components of `t` at the level `u` that sit under subscripts `> V` only (the positions that `σ` moves). `s = v_P(c)` for the counted child `c` of `i`, and `a = v_P(i)`.

Lean: `KG2` (`V3ACpVKA.lean`, namespace `Ytosk.ACpV`); it is the second field of `KAG2P` and of `KAG2` (`V3T2VRAK2.lean`). In the form of the top theorem: `T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => KG2 V a Lv cv u) M)`.

## Tree

No children. This lemma is a leaf.

## Points

- Not proved, and not narrowed by this agent. It was only separated from the first field.
- Measured on 15 sets, 1,500 matrices each (`../probe_ka.py`, `../probe_ka_cap.log`), per moving component `g` of `s − V`: 3,256 are literally moving components of `a − V`; 7,231 are `≤ Ω_s`; 134 need `≤ spArg(a, 0, ΣLv)`. The third alternative is never needed with `g ≠ d`.
- Every frame with a moving component that is not one of `a − V` has `P_1(c) = i`, row 2 of `c` equal to 1 and no upgrade at `c`. Then `s = a + W` with `W = ω^(1 + bump terms of c)`, and `s − V = (a − V) + W` (`sub_add_dist`, `V3Subst.lean`). So the open part is about the moving components of `W`, the bump summand of the child `c`.
- A route that is not tried: derive `s = add a W` from `Cons P`, split `compsAN V u n ((a − V) + W)` into the kept part of `a − V` (third alternative, literally) and `W`, and state the residual for `W` only.
- An earlier form without the third alternative (`KAG`) is false: 2,643 failures on the grafted sets (`tmp/claude/measure_kag2.py`, `V3T2VRAK2.lean`).
