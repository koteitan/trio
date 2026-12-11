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

- Grafted (2026-11-20; `run_c1_family.py` on the family of `../c1-lit-untop/graft_c1dup.py`: 21,240 standard C1 matrices with an untopped `c₀`, copies of the subtree of `c₀` and of path columns; log `c1_graft.log`): `levNT` 42,480 cases (`n = 2, 3`), `levT`, `argT`, `litT` (43,333 components) and `high`: 0 failures.
- Measured on generated sets (2026-11-20; `run_c1_family.py`, which runs `../probe_c1.py` over a whole family): the whole `tmp/top/std_b.pkl` (23,358 matrices of C1; `c1_std_b.log`) and every standard matrix above `(0,0,0)(1,1,1)` of length at most 10 (880 matrices of C1; `c1_std_low10.log`; the set from `python3 tmp/top/stdgen.py "(0,0,0)(1,1,1)" 10 3 OUT.pkl`, not committed): `C1LevT` at 46,716 and 1,760 cases, `C1Lit` at 342,533 and 1,945 components, 0 failures.
- Measured (`../probe_c1.py`, field `levNT`): 6,210 cases on capped samples of the 79 sets, 2,186 on the grafted matrices of agent QN, 196 on their second generation (`../c1_small_cap1500.log`, `../c1_graft3.log`, `../c1_gen2.log`), and 2,952 on `tmp/claude/ext1x_t2.pkl`, 184,776 on `tmp/claude/expP_t2_C.pkl` (`t2leaves_ext1x_t2.log`, `t2leaves_expP_t2_C.log` in `agents/std-has-inv`): 0 failures.
- It goes against the easy direction: the value of `r` in `T` is below its value in `M[n]`, and a frame above `r` rewrites when its state is below the argument passed on (`X₁` in `T`, `σ^{n−1} X₁` in `M[n]`). Measured with `../probe_sw.py` (`../sw_small_cap1500.log`): along the path above `r`, `B = 0` in 2,681 frames, `0 < B < X₁` in 1,054, `B ≥ σ² X₁` in 441, `X₁ ≤ B < σ² X₁` in 21; in these 21 no level `u ≤ V` arises.
- Its only user, `t2VRASeedCLast_of_lit`, needs a level `u₀` of `r` in `T` only to apply `x1_closed`, and `x1_closed` at `u₀` gives it at every `u ≥ u₀` (`comps_mono`); `c1Lit_top` and `c1LitU_of` do not use the level premise of `C1Lit`. So the weak form "every path level `u ≤ V` of `r` in `M[n]` is `≥` some level of `r` in `T`" would do. Measured (`../probe_levtw.py`, `../levtw_ext1x_t2.log`, `../levtw_graft_family.log`): on `ext1x_t2` no path level `u ≤ V` of `r` in `M[n]` occurs at all (and `0` is a level of `r` in `T` in every C1 matrix); on the grafted family the strong form holds at all 8,686 path levels, and `0` is a level of `r` in `T` in 2,553 of 5,806 C1 matrices. So the weak form gains nothing measurable.
- **Reduction to one comparison (measured 2026-12-11; `probe_chainkey.py`, logs `chainkey_graft_family.log`, `chainkey_beam_s_unt.log`, `chainkey_beamB_unt.log`, `chainkey_descA_unt.log`).** A path level `u` of `r` in `N` comes from a chain of rewriting frames `(k₀, r), (k₁, k₀), …, (k_j, k_{j−1})` with `u = v(k_j)`; each column of the chain is the last child of the next one (the chain leads to `x`). At every frame of the chain `v(k) ≤ V`, and the state `B` before the column is the same in `T` and `N`. The summands of `X₁` and of `Y` (the argument of `o_N(r)`) are at least `Ω_{V+1}` (`x1_high`, `b0_shIt`), so `H(v(c), ·)` keeps them: along the chain `y_N(c) = Y`, and `y_T(c) = X₁` as long as the frames also rewrite in `T`. So `C1LevT` follows from the agreement of `v`, of the earlier counted children and of the states, and from one comparison at each frame of the chain: `B < Y ⇒ B < X₁`. Measured: at every frame of the chain `B < X₁`, `B < Y`, `B < X_M` (`X_M` the argument of `o_M(r)`) and `Y ≤ X_M`, in 4,852 frames of the grafted family (5,806 C1 matrices) and 3, 35, 21 frames of the three untopped sets of [c1-lit-untop](../c1-lit-untop/README.md) (117, 599, 1,129 C1 matrices). At the frame where the chain stops, `B ≥ X₁` and `B ≥ Y` hold together.
- Why this is still deep: `B` is built from the values of earlier siblings, which lie before `r`, and the comparison says that no such state lies in `[X₁, X_M)`. This is the kind of statement of [frame-qn](../../../../../frame-holds/frame-qn/README.md) (a term below `X` is not in `[fsD(X, seed), X)`). Two routes that use terms only fail. (a) "`B < X₁` or `sh(B) = B`" is false at the frames above `r` (108 frames on the set of 599). (b) The closedness of `X₁` and of `Y = sh(X₁)` at a level `u ≤ V` agree on every measured matrix, but the transfer from `Y` back to `X₁` is false for terms: with `V = 0` and `s′ = ω`, `X = ψ_1(ψ_0(Ω_3))` is standard and not closed at `0` (its component `Ω_3` is above `X`), while `sh(X) = ψ_{ω+1}(ψ_0(Ω_3))` is closed at `0`.
- **The level premise is needed (2026-12-11; `probe_need.py`, `need_graft_family.log`).** At an arbitrary level `u ≤ V` (not only a path level of `r` in `N`), a component `g` of `s′ = v_N(q)` that is not a component of `V` must satisfy one of the disjuncts of the consumer: `g ≤ Ω_{s′}`, `g ≤ X₁`, `u ≠ V ∧ g ≤ X₁ + Ω_{s′}`, or `g` below a component of `V` at `u`. On the grafted family all four fail in 1,506 instances, e.g. the standard matrix `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,2,0)(2,2,1)(3,2,1)(4,0,0)(5,1,1)(6,1,1)(7,1,0)(5,1,1)(6,1,1)(7,1,0)(3,2,1)` (21 columns, `n = 2`, `u = 0`, `g = Ω_{Ω_Ω}`). So the consumer needs the level. `C1LitU` (proved) does not use it; `x1_closed` does.
- No Lean proof was attempted.
