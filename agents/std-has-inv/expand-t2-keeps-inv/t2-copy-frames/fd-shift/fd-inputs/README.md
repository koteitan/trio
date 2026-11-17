[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# fd-inputs

at a rewriting copy frame the components of `V′` and of `V` are dominated in `f(a)` (`FDIn`, narrowed to `FDInLow2`)

Status: 🚨 open

## Lemma

`N = M[n]`, `P = M[n − 1]` (`n ≥ 2`, `P` with `Good3`), `V = v_P(r)`, `V′ = v_N(r + L)`, `f = shf V V′`. Let `i ≥ r` be a guarded column of `P` (a descendant of `r` in row 1) with a frame `CL P i = Lc ++ c :: R`, `a = v_P(i)`, `pre = spArg(a, 0, Σ_{d ∈ Lc} o_P(d))`, `o_P(c) = ψ_s(y)`, such that `V < s` and the trigger holds (`pre < y` and `Ω_a < ψ_s(y)`). Say that a term `g` is dominated at the level `u` if `g ≤ Ω_{f(a)}` or `g` is below a component of `f(a)` at `u`.

`FDIn` (the form that the users read):

1. (`VDomF V V′ a`) for every level `u ≤ f(a)`, every component of `V′` at `u` is dominated;
2. for every level `u ≤ V`, every component of `V` at `u` is dominated.

`FDInLow2` (the open statement; it gives `FDIn`). Let `a*` be the base of the descent from `a`: while the head of `a − V` has a subscript `s₀ > V`, replace `a` by `s₀`. Let `h` be the head of `a* − V` and `t` its subscript (`t ≤ V`). For every level `u < V`:

1. every component at `u` of a summand `q` of `V′` with `q < h`, `u < t` and `q` not a summand of `t` is dominated (`AbsBase V V′ u a* q`);
2. every component of `V` at `u` that is not a component of `V′` at `u` is dominated.

Lean: `FDIn`, `T2CopyK FDIn` (`V3ACpFFDIn.lean`); `FDInLow2`, `FDInLow`, `AbsBase`, `desc`, `vdf_desc`, `vDomF_ge`, `fdIn_of_low`, `fdInLow_of_low2`, `hIn_of_low2` (`V3ACpFFDLow.lean`); `VDomF` (`V3RwClSh.lean`), `FDCopyRoot.frameDom_sh_root`, `FDCopyRoot.rootDom_of_seed` (`V3FDCopyRoot.lean`), `KVRA6`, `KG2T`, `t2VRAK_KVRA6_of_in` (`V3ACpFCopyT.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- **False on the grafted family** (2026-11-17, plan step 3; `../../../../probe_others_graft.py` with `probe_low.py`, `copyleaves_graft.log` in `agents/std-has-inv`): at the rewriting guarded copy frames of the 162,926 matrices, 480 components of `V` at a level `u < V` that are not components of `V′` are not dominated (field 2 of `FDInLow2`, hence of `FDIn`). Smallest matrix (34 columns): `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,2,1)(8,1,0)(9,1,0)(10,1,0)(7,2,1)(6,2,1)(7,2,1)(8,0,0)(9,1,1)(10,1,1)(11,1,0)(9,1,1)(10,1,0)(11,2,1)(12,2,1)(13,1,0)(14,2,1)(7,2,0)(8,3,1)(9,3,1)(10,1,0)(11,1,0)(12,1,0)(9,3,1)`. Field 1 of `FDIn` is `VDomF`, which fails at 25,338 components of the copy frames of the family (`probe_t2vrak`, `others_graft.log`). The parent `FDshAt` itself (with `FrameDomW`) has 0 failures there (89,089 rewriting copy frames, `probe_fdsh_graft.py`), so the reduction `hFD_res` goes through a false statement and has to be replaced.
- Users of the fields of `FDIn`, both inside `FDCopyRoot.frameDom_sh_root`. Field 1 bounds the components of `V′` that enter `sh pre` and `f(s)` (the step `introduced`). Field 2 bounds a component of `pre` or `s` that survives the shift under a component of the old `V` (`frameDom_retained_root`), and the components of `a` at the levels `≤ V` (`index_component_forward_or_old_root`).
- A second user: `t2VRAK_KVRA6_of_in` (`V3ACpFCopyT.lean`). At a level `u ≤ V` of the column, field 1 gives `VDomU` and field 2 gives the first field `KA` of `KAG2` (every component of `a` is at most `Ω_{f(a)}` or below a component of `f(a)`), which is all that the transport of `QVRAt` (`qVRAshK_KVRA6`) reads besides `KG2T`. So this lemma replaces `hFD`, `hVD` and the first field of `hAGP` (see the parent).
- `FDIn` from `FDInLow2`, proved in Lean for terms (`fdIn_of_low`, `fdInLow_of_low2`; axioms `propext`, `Quot.sound`; at a step `hIn_of_low2`). `FDInLow2` is not stronger than `FDIn` (`fdInLow_of_in`, `fdInLow2_of_low`).
  - The descent is that of agent CpV for `VDomU` (`V3ACpVVDom.lean`: `desc`, `vdu_step`, `vdu_base`, `vdu_desc`, stated for `u ≤ V`). Its proofs work for every level `u ≤ V′` (`vdf_step`, `vdf_base`, `vdf_desc`; the definitions `desc`, `AbsBase` are repeated in the namespace `Ytosk.ACpF`). A component of `V′` is dominated, or it belongs to a summand `q` with `AbsBase`. `AbsBase` here excludes every summand of `t` (its components are components of the subscript `t` of `h`, hence of `f(a*)`); `V3ACpVVDom.lean` excludes only the case `t = V`, `q` a summand of `V`.
  - At a level `u ≥ V` nothing is left (`vDomF_ge`): `AbsBase` needs `u < t ≤ V`, and at `u > V′` the term `V′` has no component. At `u = V` field 2 is empty (`comps V V = []`).
  - A component of `V` that is a component of `V′` is covered by field 1 (`fdInLow_of_low2`).
- Measured, `FDIn`, with `../probe_fd.py` (fields VDF, RT; `u` ranges over the subscripts of `V′`, `f(a)`, `sh pre`, `f(s)`, `V` and `0`, `V`, `f(a)`), `n = 2, 3`:
  - capped samples of the 79 sets below 100 MB (600 matrices of type `t = 2` per set; 32,713 matrices, 71,373 frames): field 1, 998,545 components, 0 failures; field 2, 549,085 components, 0 failures (`../fd_small_cap600.log`);
  - the first 26 of these sets with 6,000 matrices per set (81,291 matrices, 190,874 frames): field 1, 4,273,871 components; field 2, 2,414,922 components; 0 failures (`../fd_small_cap6000_first26sets.log`; the run was stopped there);
  - the whole of graftE (13,416 matrices, 33,958 frames): 0 failures in both fields.
  - the 4,793 grafted matrices of agent QN (`../../../t2-seed-frames/qn-dom-f/graft3_matrices.txt`, standard matrices at whose expansions `VSmallRAll` fails; 10,135 frames): field 1, 372,818 components; field 2, 16,811 components; 0 failures (`../fd_graft3.log`); the cases of `FDInLow2` there: no summand with `AbsBase`, 254 components in field 2, 0 failures (`low_graft3.log`). On a second generation of these grafts (416 standard matrices, `../../vra-copy-esc/gen2.py`; 832 frames): 0 failures in both fields (`../fd_gen2.log`, `low_gen2.log`).
  - the 7 sets above 100 MB, 1,500 matrices of type `t = 2` per set under the shared lock (`../probe_big.py`, `../big_cap1500.log`; graftA3 and graftQ3 have no matrix of type `t = 2`, so 7,500 matrices from expPt2, ext2, ext2n2, std_b, t2ext; 23,723 frames): field 1, 94,196 components; field 2, 37,135 components; 0 failures. The cases of `FDInLow2` there: no summand with `AbsBase`, 12 components in field 2.
  - the same with 6,000 matrices of type `t = 2` per set (`../big_cap6000.log`; 30,000 matrices, 95,843 frames): field 1, 375,978 components; field 2, 147,292 components; 0 failures. The cases of `FDInLow2` there: no summand with `AbsBase`, 70 components in field 2.
  - `FDshAt` itself has 0 failures on all 86 sets.
- Measured, the cases of `FDInLow2`, with `probe_low.py` on the same capped samples of the 79 sets (70,108 guarded columns with a rewriting frame; `low2_small_cap600.log`): field 1, 7,629 components of summands with `AbsBase`, 957 of them not `0` (1,812 components where `q` is a summand of `V`, always with `t < V`; 5,817 where `q` is the new summand of `V′`, 4,686 of them with `t = V`); field 2, 1,608 components of `V` that are not components of `V′`, 1,602 of them not `0`; 0 failures. The descent moves in 5,031 columns (`a* ≠ a`). With 3,000 matrices per set (322,372 columns; `low2_small_cap3000.log`): field 1, 36,795 components (5,163 not `0`); field 2, 6,582 components (6,564 not `0`); 0 failures. Smallest examples:
  - field 1: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,2,1)(8,2,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,1)(11,2,0)(9,2,1)(10,2,1)(11,1,0)(12,0,0)(13,1,1)(14,1,1)(10,2,0)(11,3,1)(12,3,1)(13,1,0)(14,1,0)(12,3,0)(13,1,0)(11,3,1)`, `n = 2`, column 31: `V = ψ_ω(ψ_ω(ψ_ω(ψ_0(Ω_{ω²}))))`, `V′ = V + 1`, `a = f(a) = ψ_ω(ψ_ω(ψ_ω(Ω_ω)))` absorbs `V′`, `t = ω`; the summand `q = V` of `V′` has the component `ψ_ω(ψ_ω(ψ_0(Ω_{ω²})))` at `u = 0`;
  - field 2: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(4,2,1)`, `n = 3`, column 5: `V = ω`, `V′ = ω²` (the copy root upgrades), the component `1` of `V` at `u = 0`.
- The restriction to rewriting frames is needed. `VDomF` at every guarded copy frame with a counted child (the earlier residual `T2CopyK CopyVDomK`) fails at 9 frames of graftE (`tmp/claude/hn86_20261106.log`). In the smallest one the only counted child has `o(c) = ψ_{V′}(0)`: no trigger.
- Read in `N`: `V′ = v_N(r + L)`, `f(a) = v_N(i + L)`, and at these frames `V = v_N(r)` (checked on samples of 4 sets, 12,000 pairs `(M, n)`: `v_N(r) ≠ V` occurs only for `n = 2` when no guarded column of `P` has a counted child). Both fields say that the components of the `v` of a row-1 ancestor (`r + L`, `r`) of the copy column `i + L` are dominated in `v_N(i + L)`.
- Field 2 of `FDIn` follows from field 1 and the same statement on the edge `r → r + L` ("every component of `V` at every level is at most `Ω_{V′}` or below a component of `V′`"), by `FDCopyRoot.rootDom_of_seed`. The edge statement was measured (`../probe_fd.py`, field EDGE): 22,541 pairs `(M, n)`, 0 failures. `V′ = v_N(r) + 1`, or `V′ = v_N(k)` when `r + L` upgrades to `k` in `N` (same samples, no exception). The shape of `V′` is in Lean in the files of agent CpV (`V3ACpVVDom2.lean`: `vP_eq_ctx`, `vx_shape_ctx`); field 2 of `FDInLow2` is empty when `V′ = V + 1`.
- The statement is not about prefixes. On capped samples of 6 sets (25,872 guarded columns with a rewriting frame with `V < s`): `V′` is a summand prefix of `f(a)` in 42 %, and `V` is a summand prefix of `V′` in 94 %. In the other columns a sum absorbs summands.
- A general form was measured on the matrices of 8 sets themselves (2,000 matrices per set, every type): "for a column `j` and a row-1 ancestor `p` of `j`, at every level `u ≤ v(j)` every component of `v(p)` is at most `Ω_{v(j)}` or below a component of `v(j)`". With a rewriting frame at `j`: 209,579 pairs, 0 failures. With counted children and no rewriting frame: 369,283 pairs, 0 failures (but it fails in the expansions of graftE, the 9 frames above). At leaves: 152 failures of 368,561 pairs.
- `FDInLow2` was not attacked. A proof needs the matrix: for terms alone the corresponding statement of agent CpV (the bound at `a*` for the summands with `AbsBase`) is false (`../../v-dom/absorbed-at-base/README.md`, random standard terms of size ≤ 8). Its first field is close to the residual `VDomUR2` of that directory (the same summands; here at every level `u < V` of a rewriting frame and without the alternative `sh pre`, there at the levels of the column for every copy frame).
