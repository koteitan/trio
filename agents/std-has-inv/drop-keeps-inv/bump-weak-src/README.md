[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# bump-weak-src

a weak source under a bump child has the bad shape, and a weakly changed `v′` has the weak component condition (`HBumpWeakSrc`)

Status: 🚨 open

## Lemma

Let `M` be standard (`≠ SRO`, length `≥ 2`) with `Inv3V3 M ρ rk`, `x` its last column, `ρ′` the canonical valuation of `M.take x`. Then `BumpWeakSrcB2 M x ρ ρ′` holds. It has two parts.

- Shape (`BumpWeakShapeSrcB`). Let `i` have rows 1 and 2 nonzero, `j` a bump child of `i`, `k` a child of `j` with `o(k) = ψ_w(y)`, `w ≠ 0`. Assume `k` is a weak source: `k < x`, `o′(k) ≠ o(k)` and `v′(k)` is not `⊴ v(k)` (or `k = x` is the only child of `j` and `v′(i)` is not `⊴ v(i)`). If `x` is a counted child of `i`, then the upgrade of `x − 1` fails the absorption (`UpgBad M ρ (x − 1)`) and the matrix has the bad position (`BadPos M`: the parent of `x − 1` is the bump child of a column above `x`).
- Component condition (`WeakCS2`). For every `i < x` such that `v′(i)` is not `⊴ v(i)`: `CS (v′(i))` (every component of `v′(i)` at the level `0` is below `Ω_1`), or `WCS2 (v(P_0 i)) (v′(i))` (at every level `u ≤ v(P_0 i)`, a component of `v′(i)` is at most `Ω_{v′(i)}` or at most a component of `v(P_0 i)`).

Lean: `HBumpWeakSrc` (`V3ADrDrop.lean`), `BumpWeakSrcB2` (`WfSdP2.lean`), `BumpWeakShapeSrcB` (`V3BumpDropB.lean`), `WeakCS2`, `WCSP2`, `WCS2` (`WfDrE1.lean`), `UpgBad`, `BadPos` (`V3DropMain.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Where the shape is used: in `bump_relB2` (`WfSdP2.lean`), in the weak case of the `v` step at a bump-type column `i`, when `x` is a counted child of `i`. It gives the third alternative of `CntX M ρ i`.
- Where the component condition is used: (1) in `bump_relB2`, weak case: it is the component `WCSP2 M ρ i (v′(i))` of the conclusion `PV2` at a bump-type `i`; (2) in `pv_of_hardWI` at a column `i` with `i + 1 < x` and row 2 zero that upgrades to `k`, when `v(k)` changes weakly: there `v′(i) = v′(k)`, and `WCSP2 M ρ k (v′(k))` is already known from `PV2` at `k`; what is asked is the same condition relative to `P_0(i)` in place of `P_0(k)`. If `CS (v′(k))` holds, nothing is left to prove at this use.
- At `i = x − 1` the component condition says: if `v′(x − 1) = v(P_1(x − 1)) + 1` is not `⊴ v(x − 1)`, then `WCSP2 M ρ (x − 1) (v(P_1(x − 1)) + 1)`. This is the weak alternative of the input `ua` (see `upg-abs`). When row 2 of `x − 1` is zero, the induction does not use `WeakCS2` at `x − 1`; it uses `ua` there.
- Measured (`probe_inputs.py`; random samples of at most 3,000 matrices of each of 16 sets, 37,213 matrices; 0 failures):
  - shape: 1,528 instances, all with `x − 1` upgrading to an ancestor (`t = 0`: 230, `t = 1`: 1,298). Weak sources without the condition that `x` is a counted child of `i`: 7,331 with `k < x`, 2,034 with `k = x`.
  - component condition: 14,755 instances; `CS` holds in 13,891 of them, so `WCS2` is needed in 864. 8,734 instances are at `i = x − 1`.
- The inductive form is not made. Both parts are used inside the bump frame, where the drop conclusion at the children `k` of the bump children is known (`hIH` of `bump_relB2`). At a weak source `k < x`, `PV2` at `k` gives `CntX M ρ k`; its second alternative contradicts `col M j = bump M i`, and its third alternative is the conclusion of the shape. So with `PV2` at `k` as a premise, the shape is open only when `k` has no counted child. This is read from the definitions; it is not in Lean.
- False forms found earlier (comments in `V3BumpDrop.lean`, `V3BumpDropB.lean`): the shape `children M i = [j]`, `k` first child of `j` (false on the expansions of `Bad2` matrices); the component condition with `WCS` (`g < Ω_1` in place of `g ≤ Ω_{v′}`), false on graftE.
- Earlier probes for these parts: `tmp/claude/measure_ws.py`, `tmp/wf/WfReM/hdropB.py`, `tmp/wf/WfDrE/pv2.py`.
