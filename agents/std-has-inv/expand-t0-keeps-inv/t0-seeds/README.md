[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t0-seeds

the values around `g = P_0(r)` drop by `◁` in `M[n]` (`T0SeedsN`)

Status: 🚨 open

## Lemma

At a step of type `t = 0`, for every `n ≥ 2`, every valuation `σ` of `N = M[n]` and `g = P_0(r)`:

- S1: if `r` is a counted child of `g`, then `o_M(g) = ψ_{v(g)}(X)`, `o_N(g) = ψ_{v(g)}(X′)`, `o_N(g)` is in standard form, `o_N(g) ◁ o_M(g)`, and `RClaimU U ρ σ g` for every set of levels `U`,
- S2: if `r` is the bump child of `g` (rows 1 and 2 of `g` are nonzero), then `v_N(g) ◁ v_M(g)`,
- S3: if `g` is the bump child of `p = P_0(g)` (rows 1 and 2 of `p` are nonzero), then `v_N(p) ◁ v_M(p)`.

Lean: `T0SeedsN` (`V3T0Bad.lean`), `RClaimU` (`V3RelRU.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Measured with 0 failures on the 86 sets. Not proved.
- `◁` gives `<`. The lower bounds of `t = 0` on the surjectivity side take their upper bounds from S1, S2, S3 (`hCntAtG0_of`, `hT0BaseB_of`, `hT0BaseP_of`).
- The explicit forms of `o_N(g)`, `v_N(g)`, `v_N(p)` are computed in Lean for the lower bounds (`t0_og_lb` in `V3LBT0.lean`, `t0_base_B`, `t0_base_P` in `V3LBT0B.lean`). Whether these computations shorten a proof of S1–S3 has not been checked.
- Measured classes of the base (`tmp/claude/t0base.py`, 4 sets, at most 6,000 matrices each, `n = 2, 3`): `r` counted child of `g` with all copy roots counted (15,880); the first copy root not counted (264); `r` bump child of `g` (3,726); `g` bump child of `p` (854).
