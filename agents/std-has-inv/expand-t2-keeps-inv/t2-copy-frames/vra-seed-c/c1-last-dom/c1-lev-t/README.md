[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-lev-t

case C1: the path levels `u ≤ V` of `r` in `M[n]` are levels of `r` in `M.take x` (`C1LevT`)

Status: 🚨 open

## Lemma

Case C1, `n ≥ 2`, `σ` a valuation of `N = M[n]` with `Good3`, `τ` a valuation of `T = M.take x`. Every path level `u` of `r` in `N` with `u ≤ V = v_M(r)` is a level of `r` in `T` (`LevAt T τ r u`). (The own level `v_N(r) = V = v_T(r)` needs nothing.)

Lean: `C1LevT`, `t2VRASeedCLast_of_lit`, `hSC_of_lit` (`V3ACpFSeedCLit.lean`).

## Tree

No children. This lemma is a leaf.

## Points

- Measured (`../probe_c1.py`, field `levNT`): 6,210 cases on capped samples of the 79 sets, 2,186 on the grafted matrices of agent QN, 196 on their second generation (`../c1_small_cap1500.log`, `../c1_graft3.log`, `../c1_gen2.log`), and 2,952 on `tmp/claude/ext1x_t2.pkl`, 184,776 on `tmp/claude/expP_t2_C.pkl` (`t2leaves_ext1x_t2.log`, `t2leaves_expP_t2_C.log` in `agents/std-has-inv`): 0 failures.
- It goes against the easy direction: the value of `r` in `T` is below its value in `M[n]`, and a frame above `r` rewrites when its state is below the argument passed on (`X₁` in `T`, `σ^{n−1} X₁` in `M[n]`). Measured with `../probe_sw.py` (`../sw_small_cap1500.log`): along the path above `r`, `B = 0` in 2,681 frames, `0 < B < X₁` in 1,054, `B ≥ σ² X₁` in 441, `X₁ ≤ B < σ² X₁` in 21; in these 21 no level `u ≤ V` arises.
- No proof was attempted.
