[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# not-bump-kid

the parent of a bad column is not a bump child (`NotBumpKidXU`, `notBumpKidXU_struct`)

Status: ✅ proved

## Lemma

Let `M` be a matrix with the structural invariants `RowJ` and `BumpLeaf` (every standard `M ≠ SRO` has them). For every `N`, `ρ`, `σ`, every bound `bnd`, and every column `i` of the bad set `BdXU M N ρ σ bnd`: if `m = P_0(i)` and `p = P_0(m)`, then `m` is not the bump child of `p`.

Lean: `notBumpKidX_struct`, `notBumpKidXU_struct`, `t0NotBumpKid_step` (`V3AT0NotBump.lean`); `NotBumpKidX` (`WfT2X3.lean`), `NotBumpKidXU`, `BdXU`, `notBumpKidXU_of` (`V3AbsUpgShape.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- The proof uses no open lemma and no value: `leanman check` exit code 0; `#print axioms notBumpKidXU_struct`: `propext`, `Quot.sound`.
- Proof. A bad column `i` of the kinds `BdX` and `BdU` is of bump type, so row 2 of `i` is nonzero. If its parent `m` were the bump child of `p`, then row 1 of `m` equals row 1 of `p`; `RowJ` (a column with row 2 nonzero has row 1 at least that of its parent) gives `e1(p) = e1(m) ≤ e1(i)`; `BumpLeaf` (a child `c` of a bump child of `k` with `e1(k) ≤ e1(c)` has row 2 zero) gives row 2 of `i` zero. For the third kind of `BdXU` (a column that upgrades to a column of the upgrade shape) the statement is a field of `UpgAbsShape` (`notBumpKidXU_of`).
- The statement does not depend on the type of the step, on `N`, or on the bound. The same field `NotBumpKidXU` of the `t = 2` input (`expand-t2-keeps-inv/t2-below`) is proved by the same theorem.
- On all 86 sets the field had 2 instances at `t = 0` (`tmp/codex/inv3v3_upg_inputs_audit_20261103.py`); both hold.
