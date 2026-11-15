[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# hard-gap

in a rewriting frame whose child lowers its high part, the components of the new argument above the old child are at most the new state (`HHardGap`)

Status: 🚨 open

## Lemma

Let `M` be standard (`≠ SRO`, length `≥ 2`) with `Inv3V3 M ρ rk`, `x` its last column, `ρ′` the canonical valuation of `M.take x`. Let `i < x`, let `cs` be the last counted child of `i` in `M.take x`, and let `B` be the state of the frame of `i` before `cs`. Assume

- `v′(i) = v(i)`; write `a = v(i)`,
- `o′(cs) = ψ_s(y′)` and `o(cs) = ψ_s(y)` with the same subscript `s > a`,
- both children rewrite the state: `B < y′`, `B < y`, `Ω_a < ψ_s(y′)`, `Ω_a < ψ_s(y)`,
- the high part of `y′` is below the high part of `y` (the high part of an argument is its part at or above `Ω_{s+1}`),
- the drop conclusion `PO`, `PV2` holds at `cs` and at every column `c < x` whose `o` call has a smaller rank than the `o` call of `i`.

Then every component `g` of `y′` at the level `a` with `ψ_s(y) < g` and with head subscript above `s` satisfies `g ≤ H s y′`.

`hardArgI_of_gap` and `hardArg_of_I` give the input `hard` (`HardArg`) from this.

Lean: `HHardGap`, `HardGapI`, `HardArgI`, `hard_descent`, `hardArgI_of_gap`, `hardArg_of_I`, `po_of_hardI` (`V3ADrDrop.lean`), `HardArg`, `node_ot_hard` (`V3DropStrong.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Where it is used: once, in the `o` step of the drop lemma at `i` (`po_of_hardI`), through `node_ot_hard`. It gives that the new value `o′(i) = ψ_a(H s y′)` is standard. In the other cases of that step (the high parts are equal, or `a = s`, or one side does not rewrite) the `⊴` relation of the child suffices.
- What is proved (`V3ADrDrop.lean`):
  - The inductive form `HardArgI`: the induction of the drop lemma supplies `v′(i) = v(i)` and the drop conclusion at every call of smaller rank; after the induction `HardArg` is recovered (`hardArg_of_I`).
  - `hard_descent`: descent on the size of a bad component `g` (`g > H s y′`), from `ψ_s(y′) ◁ ψ_s(y)` (`PO` at `cs`). If `g ≤ ψ_s(y)`, the definition of `◁` with `c = g` gives a component of `g` that is bad and smaller. If `g = ψ_s(β) + γ > ψ_s(y)`, then `β ≥ y > H s y′` is a bad component and smaller. A head subscript below `s` gives `g < ψ_s(y)`. What is left: `g > ψ_s(y)` with head subscript above `s`.
- Two more reductions that hold on paper and are not in Lean:
  - A component of `y′` at the level `s` is below `y′ ≤ H s y′`, because `ψ_s(y′)` is standard. So an open component is reached through a subterm with a subscript in `[a, s)`.
  - The definition of `◁` with `c = ψ_s(y)` and `VSmallF M ρ` at `(i, cs)` give: an open component is at most `B`, or at most `y`, or at most a component of `y` at the level `a`; in the last two cases it is at most `H s y`, because `y ≤ H s y` and the old value `ψ_a(H s y)` is standard. So a bad component lies above `H s y′` and at most at `H s y`.
- Measured classes of the instances of `HardArg` (`probe_hard.py`; random samples of at most 4,000 matrices of the sets Cprime, d3s, std_a, graftE, t0ext; 23,757 instances, 0 failures):
  - In every instance every component of `y′` at the level `a` is at most the high part of `y′` (this is stronger than `≤ H s y′`).
  - The low part of `y′` is `0` in 23,002 instances.
  - The high part of `y′` is a proper prefix (as a list of summands) of the high part of `y` in 1,495 instances; in 22,262 the two differ inside a summand.
  - `x` lies three or more levels below `cs` in 20,226 instances. `cs = x − 1` never occurs. `B = 0` in 12,753.
- False: the term form with the relation at `cs` only (`bf_hard.py`). `a = 0`, `s = 1`, `y′ = Ω_v` with `v = ψ_0(Ω_{Ω_1})`, `y = Ω_{Ω_1}`: `ψ_1(y′)` and `ψ_1(y)` are standard, `ψ_1(y′) ◁ ψ_1(y)`, the old value `ψ_0(H 1 y)` is standard, the high parts are `y′ < y`, but the component `Ω_{Ω_1}` of `y′` (inside the subscript `v`) is above `H 1 y′ = y′`. In a matrix this is excluded by the drop conclusion at the grandchild: the subscript would change from `Ω_1` to `ψ_0(Ω_{Ω_1})`, which is neither `⊴` nor the weak alternative of `PV2`. So a proof needs the drop conclusion at the descendants of `cs`; this is why `HardGapI` carries it for every call of smaller rank.
- Route, not carried out. Write the high parts as `hi′ = P + N′` and `hi = P + N` with `P` the common prefix of summands.
  - A component `g` of `P` is at most `P`: `g` is smaller in size than `P`, so it does not extend `P`; if `g > P`, then `g` exceeds `P` at some summand and so exceeds `H s y`, against the old value being standard. This covers the case where `hi′` is a proper prefix of `hi` and the low part is `0`.
  - Open: the components of the new tail `N′`. They come from the changed child of `cs`. On paper, when the first summand of `N` has a subscript above the head subscript `e` of `N′`: the definition of `◁` with `c = ψ_s(P + Ω_{e+1})` gives, for a largest bad component `g`, that `g ≤ P + Ω_{e+1}` or that `g` is a component at the level `a` of the subscript `e`, that is, of a new `v′` of a descendant. For the old values a bound on such components is `VSmallRAll` (levels `PathLvAll`). For the new values it is not available; `comps_small_of_lhd` transfers such a bound from `v` to `v′ ◁ v`. The case where the first summands of `N′` and `N` have the same subscript is not analysed.
- Probes: `probe_hard.py`, `probe_gap.py`, `bf_hard.py`, `show_hard.py`, `show_hard2.py` in the parent directory.
