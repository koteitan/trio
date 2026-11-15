[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# fd-inputs

at a rewriting copy frame the components of `V′` and of `V` are dominated in `f(a)` (`FDIn`)

Status: 🚨 open

## Lemma

`N = M[n]`, `P = M[n − 1]` (`n ≥ 2`, `P` with `Good3`), `V = v_P(r)`, `V′ = v_N(r + L)`, `f = shf V V′`. Let `i ≥ r` be a guarded column of `P` (a descendant of `r` in row 1) with a frame `CL P i = Lc ++ c :: R`, `a = v_P(i)`, `pre = spArg(a, 0, Σ_{d ∈ Lc} o_P(d))`, `o_P(c) = ψ_s(y)`, such that `V < s` and the trigger holds (`pre < y` and `Ω_a < ψ_s(y)`). Then:

1. (`VDomF V V′ a`) for every level `u ≤ f(a)`, every component of `V′` at `u` is at most `Ω_{f(a)}` or below a component of `f(a)` at `u`;
2. for every level `u ≤ V`, every component of `V` at `u` is at most `Ω_{f(a)}` or below a component of `f(a)` at `u`.

Lean: `FDIn`, `T2CopyK FDIn` (`V3ACpFFDIn.lean`), `VDomF` (`V3RwClSh.lean`), `FDCopyRoot.frameDom_sh_root`, `FDCopyRoot.rootDom_of_seed` (`V3FDCopyRoot.lean`), `KVRA6`, `KG2T`, `t2VRAK_KVRA6_of_in` (`V3ACpFCopyT.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Users of the fields, both inside `FDCopyRoot.frameDom_sh_root`. Field 1 bounds the components of `V′` that enter `sh pre` and `f(s)` (the step `introduced`). Field 2 bounds a component of `pre` or `s` that survives the shift under a component of the old `V` (`frameDom_retained_root`), and the components of `a` at the levels `≤ V` (`index_component_forward_or_old_root`).
- A second user: `t2VRAK_KVRA6_of_in` (`V3ACpFCopyT.lean`). At a level `u ≤ V` of the column, field 1 gives `VDomU` and field 2 gives the first field `KA` of `KAG2` (every component of `a` is at most `Ω_{f(a)}` or below a component of `f(a)`), which is all that the transport of `QVRAt` (`qVRAshK_KVRA6`) reads besides `KG2T`. So this lemma replaces `hFD`, `hVD` and the first field of `hAGP` (see the parent).
- Read in `N`: `V′ = v_N(r + L)`, `f(a) = v_N(i + L)`, and at these frames `V = v_N(r)` (checked on samples of 4 sets, 12,000 pairs `(M, n)`: `v_N(r) ≠ V` occurs only for `n = 2` when no guarded column of `P` has a counted child). Both fields say that the components of the `v` of a row-1 ancestor (`r + L`, `r`) of the copy column `i + L` are dominated in `v_N(i + L)`.
- Measured with `../probe_fd.py` (fields VDF, RT; `u` ranges over the subscripts of `V′`, `f(a)`, `sh pre`, `f(s)`, `V` and `0`, `V`, `f(a)`), `n = 2, 3`:
  - capped samples of the 79 sets below 100 MB (600 matrices of type `t = 2` per set; 32,713 matrices, 71,373 frames): field 1, 998,545 components, 0 failures; field 2, 549,085 components, 0 failures (`../fd_small_cap600.log`);
  - the whole of graftE (13,416 matrices, 33,958 frames): 0 failures in both fields.
  - Not measured on the 7 sets above 100 MB (the shared lock was busy). `FDshAt` itself has 0 failures on all 86 sets.
- The restriction to rewriting frames is needed. `VDomF` at every guarded copy frame with a counted child (the earlier residual `T2CopyK CopyVDomK`) fails at 9 frames of graftE (`tmp/claude/hn86_20261106.log`). In the smallest one the only counted child has `o(c) = ψ_{V′}(0)`: no trigger.
- Field 2 follows from field 1 and the same statement on the edge `r → r + L` ("every component of `V` at every level is at most `Ω_{V′}` or below a component of `V′`"), by `FDCopyRoot.rootDom_of_seed`. The edge statement was measured in the same run (field EDGE): 22,541 pairs `(M, n)`, 0 failures. `V′ = v_N(r) + 1`, or `V′ = v_N(k)` when `r + L` upgrades to `k` in `N` (same samples, no exception).
- The statement is not about prefixes. On capped samples of 6 sets (25,872 rewriting frames with `V < s`): `V′` is a summand prefix of `f(a)` in 42 %, and `V` is a summand prefix of `V′` in 94 %. In the other frames a sum absorbs summands.
- A general form was measured on the matrices of 8 sets themselves (2,000 matrices per set, every type): "for a column `j` and a row-1 ancestor `p` of `j`, at every level `u ≤ v(j)` every component of `v(p)` is at most `Ω_{v(j)}` or below a component of `v(j)`". With a rewriting frame at `j`: 209,579 pairs, 0 failures. With counted children and no rewriting frame: 369,283 pairs, 0 failures (but it fails in the expansions of graftE, the 9 frames above). At leaves: 152 failures of 368,561 pairs.
- No proof was attempted. A proof has to use the matrix: the shift can absorb summands of `V` in `f(a)` that `a` did not absorb.
