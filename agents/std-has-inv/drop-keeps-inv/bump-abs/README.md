[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# bump-abs

at a bump term that changes, the summands of `v(P_1 i)` are absorbed by `◁`, or the weak route holds (`HBumpAbs`)

Status: 🚨 open

## Lemma

Let `M` be standard (`≠ SRO`, length `≥ 2`) with `Inv3V3 M ρ rk`, and `x` its last column. Then `BumpAbsCB2 M x ρ` holds: for every valuation `σ′` of `M.take x` (`Cons`) and every column `i` with rows 1 and 2 nonzero such that

- no bump child of `i` has `x` as its only child, unless `v(x) = 0`, and
- the drop takes the strong route at `i` (`StrongG M x ρ i`), or the parent of `x` is not a bump child, or `v(x) = 0`,

one of the following holds. Write `W = bumpW M ρ i` for the bump term of `i` in `M` and `W′ = bumpW (M.take x) σ′ i` for the bump term in `M.take x`.

- Strong: every summand `r` of `v(P_1 i)` with `r < W` and not `r < W′` satisfies `r ◁ W`.
- Weak route: `WkVA (σ′.v i) (ρ.v i)` (`1 ≤ σ′.v i < ρ.v i`, standard), `WCSP2 M ρ i (σ′.v i)` and `CntX M ρ i`.

Lean: `HBumpAbs` (`V3ADrDrop.lean`), `BumpAbsCB2` (`WfSdH4.lean`), `StrongG`, `XParNB`, `bumpW` (`V3BumpDrop.lean`), `CntX` (`V3DropMain.lean`), `WCSP2` (`WfDrE1.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Where it is used: once, in `bump_relB2` (`WfSdP2.lean`), in the strong case of the `v` step at a bump-type column `i < x` whose `v` changes, when the bump term is not below `ε_0`. It is called with `σ′ = ρ′` and with the guard `StrongG`. Below `ε_0` the absorption is automatic (`lhd_lt_small`).
- The statement is wider than this use: it quantifies over every `σ′` and every `i` (also `i ≥ x`, where `σ′` is arbitrary), and it has the guards "the parent of `x` is not a bump child" and `v(x) = 0`, which the present drop lemma does not use. A form with `σ′ = ρ′`, `i < x`, `ChgX M x false i` and `StrongG` would suffice; it needs a copy of the bump frame (see the parent).
- An instance needs `W′ ≠ W`: a summand `r` with `r < W` and not `r < W′`.
- Measured (`probe_inputs.py`; random samples of at most 3,000 matrices of each of 16 sets, 37,213 matrices; 0 failures): 1,148,271 pairs `(M, i)` pass the guards; 2,240 of them have a summand `r` as above. Strong: 1,880. Weak route: 360. By the type of `x`: `t = 2` 2,014, `t = 1` 224, `t = 0` 2. No instance at `i = x`.
- False forms found earlier (comments in `V3BumpDrop.lean`, `WfSdH4.lean`): the absorption for every summand `r ≥ ω^2` below `W` (`BumpAbsS`, false on T0Ext: `r = ω^2` is absorbed by `W′ = Ω_1`); the form without the guards (the collapse at `x` reaches `v(i)` weakly through upgrades); the weak route with `WCSP` in place of `WCSP2` (false on graftE).
- Earlier probe: `tmp/wf/WfSdH/abcb2.py`.
