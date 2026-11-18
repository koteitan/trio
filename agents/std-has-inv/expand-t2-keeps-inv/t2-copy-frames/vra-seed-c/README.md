[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# vra-seed-c

case C: the frames of `r` in `M[n]` satisfy the condition of `VSmallRAll` (`T2VRASeedC`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

Case C (`P_0(x) = q ≠ r`, `q` not the last counted child of `r`), `n ≥ 2`, `σ` a valuation of `N = M[n]` with `Good3`. For every frame of `r` in `N` (`CL N r = Lc ++ c :: R`) and every level `u` of `r` in `N`: `QVRAt (v_N(r)) (Lc.map o_N) (o_N(c)) u`.

Lean: `T2VRASeedC`, `T2SVc0`, `t2VRASeedSVC_of` (`V3T2VRASV.lean`). The reduction: `t2VRASeedC_of_last`, `hSC_of_last` (`V3ACpFSeedCLast.lean`), `t2VRASeedCLast_of_dom`, `hSC_of_dom` (`V3ACpFSeedCDom.lean`), `hSC_res` (`V3ACpFChain.lean`), `t2VRASeedCLast_of_lit`, `hSC_res_lit` (`V3ACpFSeedCLit.lean`)

## Tree

- 🟡 [c1-last-dom](c1-last-dom/README.md) — case C1: the frame of `q` in `M[n]` satisfies the condition of `VSmallRAll`, from the components of `qnS` in `X₁` and the levels of `r` in `M.take x` (`C1Lit`, `C1LevT`)
- 🚨 [c2-last-frame](c2-last-frame/README.md) — case C2: the frame of `q` in `M[n]` satisfies the condition of `VSmallRAll` (`T2VRASeedCLast2`)

Depends on (not a child): [t2-below](../../t2-below/README.md), [sibling-v-le](../../sibling-v-le/README.md), [t2-seed-frames](../../t2-seed-frames/README.md), [c2-kids](../../c2-kids/README.md)

## Points

- The part for the case sv is proved (`t2VRASeedSVC_of`, from `T2SVc0`).
- Users of the statement.
  - `t2VRASeedSVC_ofV3U`, then `t2VRASeed_ofV3` and `vsmallRAll_expand_t2V3U2`: `VSmallRAll (M[n])` at the frames of `r`. It reads every frame and every level of `r` in `N`.
  - `t2SeedCDomR_of` (`V3CDomVRA.lean`): only `n = 2`, the frame of `q`, the level `u = V`. It gives the field `cDom` of the seed bundle (`seedVFResV3R8_of`).
- The frames of `r` in `N`. The counted children of `r` in `N` are those of `M` followed by `q`, `v_N(r) = v_M(r)`, the children before the last one of `M` keep their values, and the last one of `M` keeps its subscript with an argument that does not grow. In C1 (no upgrade from `x − 1`) this is `seed_C_dataV3`, `cl_C` and `t2SVc0_ofV3`; in C2 it is the residual `T2C2Kids` (from c2-kids). The levels of `r` in `N` are levels of `r` in `M` (`T2VRAPre`, from `hPre_of`).
- Reduction, proved in Lean (`hSC_res`, axioms `propext`, `Classical.choice`, `Quot.sound`): the hypothesis `hSC` of `translation_order_res30` follows from its hypotheses `hBXU2` (t2-below), `hSib3` (sibling-v-le), `hVF21` (t2-seed-frames), `hK6` (c2-kids) and the two new residuals of the children.
  - `t2VRASeedC_of_last`: every frame of `r` except the last one (the child `q`) is a frame of `M` or the lowered last frame of `M`; `QVRAt` there comes from `VSmallRAll M` (the argument of `vra_lift_sv`, with the last frame given at the levels of `N`: `vra_lift_lastN`). What is left is the frame of `q`: `T2VRASeedCLast`. Conversely `T2VRASeedCLast` is an instance of `T2VRASeedC` (`t2VRASeedCLast_of`).
  - `t2VRASeedCLast_of_dom`: in C1 the frame of `q` is explicit (`seed_last_CV3`): `o_N(q) = ψ_{s′}(…)` with `s′ = qnS`, and the state before `q` is `X₁ = t2X1 M r L τ` of `M.take x`. So the C1 part is a statement about `M` and `M.take x` only (c1-last-dom). The C2 part stays a statement about `M[n]` (c2-last-frame).
  - The chain facts used (`T2BelowAtV3U`, `SeedPFResV3`, `C2Kids`) are derived from the hypotheses of the top theorem without `hSC` (`chain_hBXU`, `chain_hPF`, `chain_hK` in `V3ACpFChain.lean`). The only step of the chain that uses `hSC` (`seedVFResV3R8_of`) passes the field `pf` through unchanged.
- Measured with `probe_seedc.py` on capped samples of the 79 sets below 100 MB (600 matrices of type `t = 2` per set; 1,317 matrices in C1 and 291 in C2; `n = 2, 3`; `seedc_small_cap600.log`):
  - the shape (`CL_N(r) = CL_M(r) ++ [q]`, `v_N(r) = v_M(r)`): 3,216 cases, 0 failures; the levels of `r` in `N` are levels of `r` in `M`: 0 failures; the subscript of `o_N(q)` is `qnS`: 0 failures;
  - `QVRAt`: 0 failures at every frame and level. The premise (trigger, `hi(y) ≠ 0`, a component at the level) holds at 3,474 pairs (frame, level) of the child `q`, at 6 of the last child of `M` and at 12 of the children before it. The content of the statement is the frame of `q`.
- Earlier measurement of `T2VRASeedC`: 0 failures on the 86 sets, 722 thousand cases (`Ytosk/redesign.md`).
- The same probe with 3,000 matrices per set (5,850 matrices in C1, 1,302 in C2; `seedc_small_cap3000.log`): 0 failures of the shape, the levels, the subscript and `QVRAt`.
- On the sets above 100 MB (1,500 matrices of type `t = 2` from each of expPt2, ext2, ext2n2, std_b, t2ext; `../fd-shift/probe_big.py`, `../fd-shift/big_cap1500.log`): 119 matrices in C1, none in C2; 0 failures of `QVRAt`, of `T2VRACDomT` (2,484 components), of `C1Lit` (2,484 components) and of `C1LevT` (238 cases).
- The same with 6,000 matrices per set (`../fd-shift/big_cap6000.log`): 524 matrices in C1, none in C2; 0 failures of `QVRAt`, of `T2VRACDomT` (10,052 components), of `C1Lit` (10,052 components) and of `C1LevT` (1,048 cases).
- Agent QN found standard matrices (grafted, 26 columns and more) at whose expansions `VSmallRAll` fails, in the configuration qn (`../vra-qn-dom/README.md`). On the 4,793 grafted matrices of that agent (`../../t2-seed-frames/qn-dom-f/graft3_matrices.txt`; 1,093 of them are in C1 and 8 in C2) the statements of this directory have 0 failures (`probe_txt.py`, `seedc_graft3.log`). The same on a second generation of these grafts (416 standard matrices built as in `graft5.py` of that agent, `../vra-copy-esc/gen2.py`; 98 in C1; `seedc_gen2.log`).
- A second reduction of the C1 part is in c1-last-dom: the frame of `q` from a containment of components and a statement about levels, with the step through the standard form proved (`hSC_res_lit`).
