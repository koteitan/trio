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

- Interface: the intended Lean statement (planned file `Ytosk/lean/Ytosk/V3ALbESet.lean`, namespace `Ytosk.ALbE`; state on 2026-11-15 22:20, not yet checked in Lean and not yet measured). `M` is the old matrix `A`, `ρ` its valuation, `σ` the valuation of `N = A[n]` (any valuation), `D : Bool → Nat → Prop` the set of changed calls (`true` = `o`, `false` = `v`), `Bo`, `Bv : Nat → Prop` the base calls, `X` a bound for the columns of `D` (for `t = 2`: `X = x`).

  ```
  theorem lb_engine_set (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
      (hXM : X ≤ M.length) (hDX : ∀ b i, D b i → i < X)
      (hOffO : ∀ i, i < X → ¬ D true i → σ.o i = ρ.o i)
      (hOffV : ∀ i, i < X → ¬ D false i → σ.v i = ρ.v i)
      (hBo : ∀ i, Bo i → RO η (ρ.o i) (σ.o i))
      (hBv : ∀ i, Bv i → RS η (ρ.v i) (σ.v i))
      (hEo : ∀ i, D true i → ¬ Bo i → σ.o i = oRhs M σ i)
      (hEv : ∀ i, D false i → ¬ Bv i → σ.v i = vRhs M σ i)
      (hOS : ∀ i, D true i → ¬ Bo i → OShapeS M D i)
      (hVS : ∀ i, D false i → ¬ Bv i → VShapeS M D i)
      (hSo : ∀ i, D true i → Single (σ.o i))
      (hSv : ∀ i, D false i → isOT (σ.v i) = true)
      (hLeaf : ∀ i L c R, D true i → ¬ Bo i → ¬ D false i → children M i = L ++ c :: R → Bo c →
        σ.o i ≤ ρ.o i ∨ (∀ s' y', σ.o c = psi s' y' z → ¬ Trig (ρ.v i) (preState M ρ i L) s' y') ∨
          (∀ s, ρ.o c = psi s z z → ∃ s', σ.o c = psi s' z z)) :
      ∀ b i, D b i → EngLBG η ρ σ Bo b i
  ```

  - `EngLBG η ρ σ Bo true i` is `RO η (ρ.o i) (σ.o i)` and "if `i` is not a base, a zero argument stays zero"; `EngLBG η ρ σ Bo false i` is `RS η (ρ.v i) (σ.v i)` (`V3LBEngineG.lean`).
  - `OShapeS M D i` (`OShapeD` with `D` in place of `DepX M x`): either `D false i` and every child of `i` is uncounted; or `¬ D false i` and `children M i = L ++ c :: R` with `c` counted, `D true c`, every child in `R` uncounted, no counted child in `L` in `D`.
  - `VShapeS M D i` (`VShape` with `D`): `entry M 1 i ≠ 0`, the row-1 parent of `i` is not in `D`, and either `entry M 2 i = 0` and `upg M i = some k` with `D false k` (any `k`, not only `i + 1`); or `entry M 2 i ≠ 0` and `children M i = L ++ [j]`, `col M j = bump M i`, `children M j = K ++ [k]`, `D true k`, no `d ∈ K` in `D`, and for every bump child `d ∈ L` no child of `d` in `D`.
  - What a class lemma has to supply: the set `D` (all calls with a column `< x` whose value changes; `hOffO`, `hOffV` say that nothing else below `x` changes), the bases with `RO` / `RS` (both bounds; strict lower bound or `η ≠ 0`), "`σ` satisfies the equation of `A`" at the non-base calls (from `Cons N σ` and the equality of the two right sides), the two shapes, and `hLeaf` at an `o` frame whose `D` child is an `o` base (one of: the upper bound of the parent; no trigger on the new side; a zero argument of the base stays zero).
  - Neither `DepX` nor `glueQ` nor the last column `x` occurs. A base may be an `o` call or a `v` call, in any number.
- Reason: for `t = 2` the dependency set is not `DepX` (see the points of the parent).
- In `t = 0` the glued valuation `glueQ` turned out to equal `σ` on every column. Stating the engine directly with `σ` removes that detour.
- The proof of `lb_engine_gen` is an induction on the rank; the frame steps use only the term lemmas and the shape hypotheses, so it is expected to carry over. This has not been checked.
