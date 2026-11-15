[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# engine-on-call-set

the engine for an arbitrary set of calls, not tied to `DepX` and `glueQ`

Status: 🚨 open

## Lemma

Let `D` be a set of calls (a call is `(o, i)` or `(v, i)`), with base calls `Bo`, `Bv ⊆ D`, and let `σ` be a valuation with:

- `σ` equals `ρ` at every call outside `D`,
- at every non-base call of `D`, `σ` satisfies the defining equation of `M`,
- every non-base call of `D` has exactly one dependency in `D`,
- the relation (`RO` for `o`, `RS` for `v`) holds at the base calls.

Then the relation holds at every call of `D`.

Lean: not stated yet; template: `lb_engine_gen` (`V3LBEngineG.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Not started. The statement above is the plan, not a checked Lean statement.
- Reason: for `t = 2` the dependency set is not `DepX` (see the points of the parent).
- In `t = 0` the glued valuation `glueQ` turned out to equal `σ` on every column. Stating the engine directly with `σ` removes that detour.
- The proof of `lb_engine_gen` is an induction on the rank; the frame steps use only the term lemmas and the shape hypotheses, so it is expected to carry over. This has not been checked.
