[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# eval-defined

`eval(M)` is defined for every standard `M ≠ SRO`

Status: ✅ proved

## Lemma

For every standard `M ≠ SRO`, the defining recursion of `v` and `o` does not loop: there is a rank function `rk` (`Rk M rk`), and `eval(M)` has a value (`∃ t, Val M t`).

Lean: `rk_std`, `val_std` (`V3Total.lean`), `agree_of_cons` (`V3Congr.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Proved without hypotheses. Nothing is left to do here.
- `Val M t` means `∃ ρ rk, Cons M ρ ∧ Rk M rk ∧ root M ρ = t`.
- Two valuations of the same matrix agree (`agree_of_cons`). Use it to move a fact about one valuation to another valuation of the same matrix.
