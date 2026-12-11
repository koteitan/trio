[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-last-frame

case C2: the frame of `q` in `M[n]` satisfies the condition of `VSmallRAll` (`T2VRASeedCLast2`)

Status: 🚨 open

## Lemma

Case C2: `P_0(x) = q ≠ r`, `q` is not the last counted child of `r`, and `upg M (x − 1) = some k`. Let `n ≥ 2` and `σ` a valuation of `N = M[n]` with `Good3`. For every level `u` of `r` in `N`:

`QVRAt (v_M(r)) ((CL M r).map o_N) (o_N(q)) u`.

That is: if the frame of `q` has a trigger (`B < y` and `Ω_{v(r)} < o_N(q) = ψ_s(y)`, `B` the state built from the counted children of `r` in `M` with their values in `N`) and the high part of `y` is not `0`, then every component of `s` at a level `u ≤ v(r)` is at most `Ω_s`, at most `B`, or below a component of `v(r)` at `u`.

Lean: `T2VRASeedCLast2`, `t2VRASeedCLast_of_dom` (`V3ACpFSeedCDom.lean`), `T2VRASeedCLast` (`V3ACpFSeedCLast.lean`), `T2C2Kids` (`V3VRAPreC.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- On the C2 grafts of 2026-11-20 (19,381 C2 matrices: `graft_c0dup.json`, `graft_pathdup.json`, `graft_gen2.json` and the two prefix generations of `../../../t2-seed-frames/c2-root-frames/c2-q-frame/c2-chain-path`; `agents/std-has-inv/probe_others_graft.py` with `../probe_seedc.py`, `probe_c2lit.py`; log `agents/std-has-inv/c2leaves_c2grafts.log`): `LastM` 52,660 cases (20,030 live), `QVRAt` at the last, earlier and `c₀` frames, the field `BL` (353,562 components): 0 failures. Only the stronger observation `B0` (all components at level 0) fails, at 14,360 of 990,590 components, as on the grafted family of 2026-11-17.
- **The C1 view, measured (2026-11-19; `probe_c2lit.py`, `run_c2lit_sets.py`; logs `c2lit_graft_family.log`, `c2lit_sets_cap2000.log`).** Write `qnS = V + W`. On the grafted family (8 matrices of C2) and on the sets below 100 MB, 2,000 matrices of type `t = 2` sampled from each (922 matrices of C2; 1,844 pairs `(M, n)`): `v_N(q) = qnS`, the frame of `q` in `N` always rewrites, and all 158,806 components of `W` at the levels `u ≤ V` of `r` in `N` are literal components of the state `B_N` before `q`. So, as for C1 (`../c1-last-dom`, `C1Lit`), the components of the subscript are literal components of the state. What C1 has and C2 lacks: there the state `X₁` is the whole argument of `o_T(r)`, so its components at the levels of `r` are below it (`x1_closed`); here `B_N` is the state before the last child `q`, not an argument, so `g ≤ B_N` needs another reason.
  - Measured on the same sample: `B_N` is closed at every level `u ≤ V` of `r` in `N` (every component of `B_N` at `u` is `≤ B_N`; 2,908 pairs, no exception), and `W` is a subterm of `v_N(c₀) = v_M(c₀)` whenever `c₀` is topped in `M` (1,728 of 1,844 pairs; 8 more with `c₀` not topped; in the other 108 `c₀` is not topped and `W` is elsewhere in `B_N`). So the lemma would follow from three parts: the literal containment along the chain of `c1Lit_top` read in `M`, the shape fact that `B_N` ends with `o_N(c₀)`, and the closure of `B_N` at the levels of `r` in `N`. The last part has no proof like `x1_closed`. Not attempted.
- `tmp/top/std_b.pkl` (7,410,825 standard matrices of length at most 14) has no matrix of case C2 (`probe_c2lit.py`, `c2lit_std_b.log`, 2026-11-20); C2 needs longer matrices, so the generated set does not test this lemma. Neither does the region below `std_b` up to length 10 (3,227,924 matrices, `c2lit_std_low10.log`).
- On the grafted family (2026-11-17, plan step 3; `agents/std-has-inv/probe_others_graft.py` with `../probe_seedc.py`, `surj_graft.log`): the lemma holds (C2: 24 frames of `q`, 12 live; C1 `LastM`: 16,094 cases, 7,910 live; 0 failures). The observation B0 below (every component at the level `0` is at most `B`) is false there: 6 components in C2 and 2,874 in C1; the field BL (the levels of `r` in `N`), which is what the lemma reads, has no failure.
- It is the last frame of `T2VRASeedC` at the C2 configurations (`CL_N(r) = CL_M(r) ++ [q]` and `v_N(r) = v_M(r)` by `T2C2Kids`).
- Measured with `../probe_seedc.py` on capped samples of the 79 sets below 100 MB (291 matrices in C2, `n = 2, 3`): 922 pairs (frame, level), the premise holds at 882, 0 failures. The subscript of `o_N(q)` is `qnS` in every case.
- At the frames with a trigger every component of the subscript is at most the state `B`: 49,466 components at the levels of `r` in `N` (field BL) and 53,842 components at the level `0` (field B0), 0 failures in both.
- It is not reduced to a statement about `M` alone. In C2 the state before `q` in `N` is not the state of `M` and not the state of `M.take x` (checked on 72 matrices in C2 from samples of 8 sets, `n = 2, 3`: it differs from both in every case, although `CL_{M.take x}(r) = CL_M(r)` and `v_{M.take x}(r) = v_M(r)`). The last counted child of `r` in `M` keeps its subscript in `N` and its argument does not grow, the earlier ones keep their values (`T2C2Kids`). So the route of c1-last-dom through `M.take x` does not carry over as it is.
- No proof was attempted.
- **New C2 matrices (2026-12-11; `agents/std-has-inv/c2leaves_ext1.log`).** The same probes (`probe_others_graft.py` with `../probe_seedc.py`, `probe_c2lit.py`) on the 7,193 C2 matrices of `ext1_c2_prefix.json` and `ext1_c2_gen2.json` of `../../../t2-seed-frames/c2-root-frames/c2-q-frame/c2-chain-path` (one new column added to prefixes, two generations): `LastM` 16,574 cases (3,290 live), `QVRAt` at the last, earlier and `c₀` frames, the field `BL` (14,176 components): 0 failures. Only the observation `B0` fails (240 of 242,490 components), as before.
