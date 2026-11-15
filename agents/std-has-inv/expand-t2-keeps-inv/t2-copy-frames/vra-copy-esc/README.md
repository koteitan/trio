[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# vra-copy-esc

a component of a copy frame that escapes the three bounds lies at a level of the source column (`T2VRACopyEsc2`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

`N = M[n]`, `P = M[n − 1]` (`n ≥ 2`, both with `Good3`), `i ≥ r` a column of `P`, and a frame of the copy column `i + L` in `N` (`CL N (i + L) = Lc ++ c :: R`, `o_N(c) = ψ_s(y)`, `pre = spArg(v_N(i + L), 0, Σ_{d ∈ Lc} o_N(d))`) where the trigger holds and the high part of `y` (above `Ω_{s+1}`) is nonzero. Let `u` be a level of `i + L` in `N` with `¬ v_N(i + L) < u`, and `g` a component of `s` at `u` with `Ω_s < g`, `pre < g`, and `g` not below any component of `v_N(i + L)` at `u`.

Then `u` is a level of `i` in `P` and `u ≤ v_P(r)`.

Lean: `T2VRACopyEsc2` (`V3T2SmallV3U2.lean`), `t2VRACopyEsc2_of`. The reduction: `T2VRACopyEsc3`, `vsmallRAll_expand_t2V3U3`, `t2VRACopyEsc2_of_vra`, `hCopy_of_esc3` (`V3ACpFCopyEsc3.lean`), `hCopy_res`, `hCopy_res2` (`V3ACpFChain.lean`); the weaker forms `T2VRACopyEsc4`, `qVRAt_sh_high` (`V3ACpFEsc4.lean`, `V3ACpFHigh.lean`)

## Tree

- 🟡 [esc-with-vra](esc-with-vra/README.md) — the levels of the copy columns, with `VSmallRAll` of `M[n − 1]` as a hypothesis (`T2VRACopyEsc4`)

Depends on (not a child): [vra-qn-dom](../vra-qn-dom/README.md), [vra-seed-c](../vra-seed-c/README.md), [v-dom](../v-dom/README.md), [kag-prefix](../kag-prefix/README.md), [t2-below](../../t2-below/README.md), [sibling-v-le](../../sibling-v-le/README.md), [t2-seed-frames](../../t2-seed-frames/README.md), [c2-kids](../../c2-kids/README.md)

## Points

- It is a weakening of `T2VRACopyEsc` (`t2VRACopyEsc2_of`): only components that are not below a component of `v_N(i + L)` are asked.
- User: only `vsmallRAll_expand_t2V3U2` (`V3T2SmallV3U2.lean`), at a copy frame of `N` after the three alternatives of `QVRAt` have failed for `g`. It passes the conclusion to `copyFrame_VRA`: "`u` is a level of `i` in `P`" gives `QVRAt` of the frame of `P` at `u`; "`u ≤ V`" is read only at the guarded columns (for the condition `K` and the transport).
- The premise never holds: it is the negation of the instance of `QVRAt` at this frame and level, so it contradicts `VSmallRAll N` (`t2VRACopyEsc2_of_vra`). The statement is true only vacuously, and it is equivalent to: `QVRAt` holds at the copy frames of `N` at every level that is not a level `≤ V` of the source column.
  - Measured with `probe_esc.py` on capped samples of the 79 sets below 100 MB (600 matrices of type `t = 2` per set, `n = 2, 3`): 1,107,221 components at the copy frames and levels of the statement, none escapes the three bounds (`esc_small_cap600.log`).
  - On the 4,793 grafted matrices of agent QN (`../../t2-seed-frames/qn-dom-f/graft3_matrices.txt`), where `VSmallRAll` of the expansions fails at a seed frame: 619,867 components at the copy frames, none escapes (`esc_graft3.log`). On a second generation of these grafts (416 standard matrices, `gen2.py`, `graft_gen2_matrices.txt`): 34,777 components, none escapes (`esc_gen2.log`).
  - Earlier measurement on the whole of the 5 graft sets where `T2VRACopyEsc` fails (`tmp/claude/esc2_20261106.log`): 13,674 cases of `T2VRACopyEsc`, no case of `T2VRACopyEsc2`.
- The present form cannot be proved on its own. It gives `Good3` of `P` but not `VSmallRAll P`. At an unguarded copy column the frame of `N` is the frame of `P`; at a level `u > V` of `P` (4,488 components in the sample) the conclusion `u ≤ V` is false, so the premise has to be refuted, and that needs `VSmallRAll P`. A proof of the present form has to rebuild `VSmallRAll (M[n − 1])`, that is, the whole induction of `vsmallRAll_expand_t2V3U2` with its other residuals.
- Reduction, proved in Lean (`hCopy_res`, axioms `propext`, `Classical.choice`, `Quot.sound`): the hypothesis `hCopy` of `translation_order_res30` follows from its hypotheses `hBXU2`, `hSib3`, `hVF21`, `hK6`, `hQNd`, `hSC`, `hVD`, `hAGP` and the weaker residual `T2VRACopyEsc3` (esc-with-vra). `vsmallRAll_expand_t2V3U3` is the user with the weaker residual (the induction on `n` has `VSmallRAll P` at hand); it gives `VSmallRAll (M[n])` for every `n`, which refutes the premise of `T2VRACopyEsc2`. `hCopy_res2` takes the new residuals of vra-seed-c in place of `hSC`.
- The weaker residual can also be used directly: `hN_of_in3` (`V3ACpFCopyT.lean`) derives the input `hN` of the engines from `T2VRACopyEsc3`, `FDIn` and `KG2T`, without going back to `T2VRACopyEsc2` (see [fd-shift](../fd-shift/README.md)).
- A still weaker residual suffices on that route: `T2VRACopyEsc4` (esc-with-vra) also accepts a level `f(u′)` with `u′ > V` a level of the source column at a guarded column, because `QVRAt` moves from `u′` to `f(u′)` with no frame condition (`qVRAt_sh_high`, proved). `hN_of_in4`, `hN_res6`, `inv3V3_resCpF4` (`V3ACpFEsc4.lean`). `T2VRACopyEsc2` itself is not derived from `T2VRACopyEsc4`; it follows from `VSmallRAll` of the expansions (`t2VRACopyEsc2_of_vra`), which `vsmallRAll_expand_t2V3U4` gives.
- Classes of the (frame, level, component) triples in the sample (`probe_esc.py`). Level class: A = `u = f(u′)` for a level `u′ ≥ V` of `i` in `P`; B = `u` is a level of `i` in `P`.

  | level | column | components | origin of the component |
  |---|---|---|---|
  | B, `u ≤ V` | guarded | 918,247 | image under `sh` 814,343; component of `V′` 102,340; other 1,564 |
  | B, `u ≤ V` | unguarded | 129,859 | the component of the source |
  | A, `u > V` | guarded | 14,823 | image under `sh` of a component at `u′` (all) |
  | A, `u > V` | unguarded | 39,804 | the component of the source |
  | B, `u > V` | unguarded | 4,488 | the component of the source |

  No level outside A and B occurred, and no guarded column with a level of class B above `V`.
