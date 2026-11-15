[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t0-absorb

the absorption input of `t = 0` (`T0AbsWU`)

Status: ⬜ open

## Lemma

At a step of type `t = 0`, for every `n ≥ 2` and every valuation `σ` of `N = M[n]`:

- `AbsWNxU M N r ρ σ`: the repaired absorption input — the absorption holds, or the matrix has the bad shape, or it has the upgrade shape,
- `NotBumpKidXU M N r ρ σ`: the parent of a bad column is not a bump child.

Lean: `T0AbsWU` (`V3T0AbsUpg.lean`), `AbsWNxU`, `NotBumpKidXU` (`V3AbsUpgShape.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- The strong forms are false on standard matrices: the strong absorption `BumpAbsLo`, and the strong absorption at an upgrade `T0UpgAbsV2` (failures in the generated sets `std_a` and `std_b`; the false shape is `r = x − 1`). The present form has the alternatives "bad shape" and "upgrade shape".
- Measured with 0 failures on the 86 sets. Not proved.
- The same pair `AbsWNxU`, `NotBumpKidXU` appears at `t = 2` (`expand-t2-keeps-inv/t2-below`).
