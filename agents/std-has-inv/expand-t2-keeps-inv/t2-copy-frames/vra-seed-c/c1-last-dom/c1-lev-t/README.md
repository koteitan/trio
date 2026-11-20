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

- Grafted (2026-11-20; `run_c1_family.py` on the family of `../c1-lit-untop/c1-untop-path/graft_c1dup.py`: 21,240 standard C1 matrices with an untopped `c₀`, copies of the subtree of `c₀` and of path columns; log `c1_graft.log`): `levNT` 42,480 cases (`n = 2, 3`), `levT`, `argT`, `litT` (43,333 components) and `high`: 0 failures.
- Measured on generated sets (2026-11-20; `run_c1_family.py`, which runs `../probe_c1.py` over a whole family): the whole `tmp/top/std_b.pkl` (23,358 matrices of C1; `c1_std_b.log`) and every standard matrix above `(0,0,0)(1,1,1)` of length at most 10 (880 matrices of C1; `c1_std_low10.log`; the set from `python3 tmp/top/stdgen.py "(0,0,0)(1,1,1)" 10 3 OUT.pkl`, not committed): `C1LevT` at 46,716 and 1,760 cases, `C1Lit` at 342,533 and 1,945 components, 0 failures.
- Measured (`../probe_c1.py`, field `levNT`): 6,210 cases on capped samples of the 79 sets, 2,186 on the grafted matrices of agent QN, 196 on their second generation (`../c1_small_cap1500.log`, `../c1_graft3.log`, `../c1_gen2.log`), and 2,952 on `tmp/claude/ext1x_t2.pkl`, 184,776 on `tmp/claude/expP_t2_C.pkl` (`t2leaves_ext1x_t2.log`, `t2leaves_expP_t2_C.log` in `agents/std-has-inv`): 0 failures.
- It goes against the easy direction: the value of `r` in `T` is below its value in `M[n]`, and a frame above `r` rewrites when its state is below the argument passed on (`X₁` in `T`, `σ^{n−1} X₁` in `M[n]`). Measured with `../probe_sw.py` (`../sw_small_cap1500.log`): along the path above `r`, `B = 0` in 2,681 frames, `0 < B < X₁` in 1,054, `B ≥ σ² X₁` in 441, `X₁ ≤ B < σ² X₁` in 21; in these 21 no level `u ≤ V` arises.
- Its only user, `t2VRASeedCLast_of_lit`, needs a level `u₀` of `r` in `T` only to apply `x1_closed`, and `x1_closed` at `u₀` gives it at every `u ≥ u₀` (`comps_mono`); `c1Lit_top` and `c1LitU_of` do not use the level premise of `C1Lit`. So the weak form "every path level `u ≤ V` of `r` in `M[n]` is `≥` some level of `r` in `T`" would do. Measured (`../probe_levtw.py`, `../levtw_ext1x_t2.log`, `../levtw_graft_family.log`): on `ext1x_t2` no path level `u ≤ V` of `r` in `M[n]` occurs at all (and `0` is a level of `r` in `T` in every C1 matrix); on the grafted family the strong form holds at all 8,686 path levels, and `0` is a level of `r` in `T` in 2,553 of 5,806 C1 matrices. So the weak form gains nothing measurable.
- No proof was attempted.
