[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# vra-copy-esc

a component of a copy frame that escapes the three bounds lies at a level of the source column (`T2VRACopyEsc2`)

Status: ⬜ open

## Lemma

`N = M[n]`, `P = M[n − 1]` (`n ≥ 2`, both with `Good3`), `i ≥ r` a column of `P`, and a frame of the copy column `i + L` in `N` (`CL N (i + L) = Lc ++ c :: R`, `o_N(c) = ψ_s(y)`, `pre = spArg(v_N(i + L), 0, Σ_{d ∈ Lc} o_N(d))`) where the trigger holds and the high part of `y` (above `Ω_{s+1}`) is nonzero. Let `u` be a level of `i + L` in `N` with `¬ v_N(i + L) < u`, and `g` a component of `s` at `u` with `Ω_s < g`, `pre < g`, and `g` not below any component of `v_N(i + L)` at `u`.

Then `u` is a level of `i` in `P` and `u ≤ v_P(r)`.

Lean: `T2VRACopyEsc2` (`V3T2SmallV3U2.lean`), `t2VRACopyEsc2_of`

## Tree

No children. This lemma is a leaf.

## Points

- It is a weakening of `T2VRACopyEsc` (`t2VRACopyEsc2_of`): only components that are not below a component of `v_N(i + L)` are asked.
- Measured with 0 failures on the 86 sets. Not proved.
