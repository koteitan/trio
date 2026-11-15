[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-low-cuts

the cuts `u` that are not at or above a level of `r`: the components of `s′` that are not below `Ω_{v(q)}` and are visible at no level of `r` (`QNLowF2`)

Status: 🚨 open

## Lemma

Case qn with `Lc ≠ []` (notation of the parent: `V = v(r)`, `B = t2B V ρ Lc`, `s′ = qnS M ρ r L q`). Let `u` be a cut with `¬ V < u` such that no level `u_0` of `r` (`LevAt M ρ r u_0`) has `u_0 ≤ u`. For every component `g` of `s′` at `u` with `¬ g ≤ Ω_{v(q)}` that is not a component of `s′` at any level `u_0 ≤ V` of `r`:

`g ≤ B`, or `g ≤ d` for a component `d` of `B` at `u`, or `g ≤ d` for a component `d` of `V` at `u`.

Lean: `QNLowF2`, `qnLowF_of2` (`V3AQNLow.lean`); the form without the last premise is `QNLowF` (`V3AQNPath.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Measured with `../qn4.py` on expPt2 (2,460,115 matrices; 4,068 frames with `Lc ≠ []`, 1,850 of them with a cut below every level of `r`): 33 instances, 0 failures. 25 instances hold by `g ≤ B`, 8 by a component of `B`, none needs a component of `V`. The other sets: see `../qn5_*.log`.
- The smallest instance that needs a component of `B` (22 columns, in expPt2):
  `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,0,0)(5,1,1)(6,1,1)(7,1,0)(4,0,0)(5,1,1)(2,2,1)(3,2,1)(4,0,0)(5,1,1)(6,1,1)(7,1,0)(4,0,0)(5,1,0)(3,2,1)`.
  Here `r` is column 4, `q` is column 13, `V = 1`, the only level of `r` is `V`, and the cut is `u = 0`. `s′ = ψ_0(A)` with `A = Ω_{Ω_1} + ψ_0(Ω_{Ω_1} + ψ_0(Ω_1))`, and the component is `g = A` (the argument of `ω^S`; it is visible at the cut `0` because the level of `ω^S` is `0 < V`). `B = Ω_{v(d)}` for the earlier sibling `d` (column 5) with `v(d) = ψ_0(A_d)`, `A_d = Ω_{Ω_1} + ψ_0(Ω_{Ω_1} + ψ_0(Ω_ω)) ≥ A`: the bound is the component `A_d` of `B`.
- What it says: below the levels of `r`, the components of the bump structure of `q` are dominated by the components of the earlier counted siblings of `q` (through `B`). It is a statement about siblings, like `../../../sibling-v-le`, not about the ancestors.
- Not attempted in Lean. The route of the parent (the standard form of the ancestors) stops at the lowest level of `r`: the frame above the top column of the path does not rewrite, and what the standard form gives there is a bound by the earlier siblings of that column, not by `B`.
- The last premise (visible at no level of `r`) is the narrowing of `qnLowF_of2`: a component that is also a component of `s′` at a level `u_0` of `r` satisfies `T2VRAQNDom` at `u_0`, which gives the bound at `u`.
