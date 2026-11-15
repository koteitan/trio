[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qr-no-switch

case qr: the trigger at the last child before `x` does not switch off in the drop (`QRNoSwitchD`)

Status: 🚨 open

## Lemma

Case qr: `P_0(x) = P_2(x) = r`, no column upgrades to `x`, `CL M r = L′ ++ [c] ++ [x]`, and `upg M (x − 1) ≠ none`. Let `T = M.take x`, `V = v(r)`, `B′ = spArg(V, 0, Σ_{d ∈ L′} o_M(d))`, `o_M(c) = ψ_s(y)`, `o_T(c) = ψ_s(y′)`.

If `B′ ≠ 0`, `y′ ≠ 0`, `y′ ≤ y`, `B′ < y` and `Ω_V < ψ_s(y)` (the trigger holds in `M`), then `B′ < y′`.

Lean: `QRNoSwitchD` (`V3QRNoSwitchD.lean`), `QRNoSwitchC` (`V3QRNoSwitchC.lean`), `qr_c_facts`, `qr_c_unchanged`; consumer: `seed_last_qrV3` (`V3SeedVF.lean`), `qr_w1_of`

## Tree

No children. This lemma is a leaf.

## Points

- This is one of the unsolved cores of the order side. Type: "the change of the value of the last leaf does not switch a trigger". `../../c2-kids` (second field) has the same core.
- Proved: the case `B′ = 0`; `s = s′`, `0 < y′ ≤ y` and the second component of the trigger (`qr_c_facts`); if `upg M (x − 1) = none` the value of `c` does not change (`qr_c_unchanged`).
- The open case `upg M (x − 1) = some u` has 197 instances in 8 sets. In all of them `x − 1` is the last child of its parent, and its row 2 is 0.
- Measured in all 197 (`tmp/claude/qr_gap.py`): `y′ ◁ y`; `B′ < head(y′)`; `head(y)` comes from the trigger rewriting `H` at the first counted child `e1` of `c`; `v(d) > v(e1)`. 182: `e1` is the only counted child of `c` and `x − 1` is in its subtree. 15: two counted children, the head does not change.
- The sibling `d` (the only element of `L′`) has a fixed shape (`tmp/claude/qr_d_shape.py`): its subtree is `[d, d+1, d+2]`, `d + 1` is the bump child, `d + 2` is a leaf with `upg(d + 2) = c`, `c = d + 3`, `v(d + 2) = v(c)`. So `B′ = o(d) = ψ_{v(d)}(0)` with `v(d) = v(r) + ω^(1 + ω^(ψ_{v(c)}(0)))`, and the lemma is a threshold statement about `c` alone: `arg_M(c) > ψ_{v(d)}(0)` implies `arg_T(c) > ψ_{v(d)}(0)`.
- Leaf substitution (`tmp/claude/qr_subst.py`, `lsp.py`): in all 197, `y′` is `y` with some occurrences of `ℓ = o_M(x − 1)` replaced by `ℓ′ = o_T(x − 1)`, and no replaced occurrence is before or properly above the first position where `B′` and `y` differ. These two facts and a term lemma give the statement, but both facts are specific to this frame.
- Routes that failed: (1) `◁` and comparisons of components are too weak (one instance has no gap). (2) Showing `X ≤ B` directly fails when `B′ = Y_hi + β`, `β ≠ 0`. (3) The induction "some column `f` on the path has `v(f) ≥ v(d)`, and above it every column is a first counted child" fails (59 without such `f`; 102 where `f` has no counted child in `T` and its `v` changes): the change also enters `v` through the bump terms (`tmp/claude/qr_path.py`). (4) The shape of the head is not preserved along the path (39 of 197 keep it at all levels; `tmp/claude/qr_topshape.py`). (5) A general invariant "leaf substitution is stable" fails for a general drop: 37–77% of the columns whose `o` changes are not leaf substitutions (a summand of the parent's `v` disappears when `x` is a bump child; the normalization changes the structure, e.g. `Ω_ω + 1 → Ω_1`).
- Candidate not yet tried: "a nonzero argument of `v` at a column whose `v` changes stays nonzero in the drop", from the drop inputs (`VSmallNew`, `ua`).
- Other probes: `tmp/claude/measure_noswitch.py` … `measure_noswitch4.py`, `noswitch_ex.py`, `noswitch_path.py`, `noswitch_shape.py`.
