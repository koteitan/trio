[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# agents

Working tree for agents: the structure of the work toward the goal below, one directory per lemma.

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Goal

**Build the conversion function from BMS (Bashicu matrix system) to the extended Buchholz psi function, based on
Ytosk's method.**

- The function is Ytosk's translation `eval`, given by the values `v` and `o` of the columns of a matrix. Source:
  the blog post
  [Algorithm that changes BMS matrices into ordinals up to SRO](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO).
  It is defined in Lean under `Ytosk/lean/Ytosk/`.
- Domain: the standard matrices below SRO = `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(2,0,0)`. Below SRO three rows are
  enough. Target: the terms of the extended Buchholz psi function in standard form
  (`T ::= 0 | ψ_a(b) + c`, where the subscript `a` is a term).
- "Built" means proved in Lean: `eval` is defined on every standard matrix below SRO, it preserves the order, and
  it is surjective onto the standard-form terms below the limit. Together: `eval` is an order isomorphism.
- The original goal of this repository was a termination proof for trio sequences (3-row BMS). Termination of BMS
  has since been proved by another method (https://github.com/koteitan/bms-wo-sigma-1). Termination is no longer
  a goal here; do not spend work on it.

## Plan

The order in which the open lemmas are to be closed, up to the goal. Rewritten on 2026-11-16 by the orchestrator,
after the workflow of 2026-11-15 (15 agents in parallel, one per group of open lemmas; stopped on 2026-11-16 at
02:05 at the user's request). The reason for the new order is in step 1.

**The order may be changed.** It is a judgment, not a rule. Change it when there is a reason: a measurement, a
failed route, a dependency that was not known, a shorter way. Then rewrite the steps and the table below, and
write the reason into the step.

How far an open lemma has been tried. This is separate from the status mark: every lemma in the table is 🚨.

- 🧭 route known: there is no Lean proof yet, but the measurements are done and the method worked on a
  neighbouring case.
- ❔ not examined: it was measured, and no proof of the present form was attempted. Its difficulty is not known.
- ⛔ tried, set aside: proofs were attempted and the routes failed, or the present form is false. Its README lists
  the failed routes.

### Steps

1. **Repair `Inv3V3`.**
   - Why first: `std-has-inv` is false. The standard matrix `Ytosk.AQN.Cex.N` (33 columns, below SRO) has no
     valuation with `Inv3V3` (`not_inv3V3`, `V3AQNCex.lean`): the fields `vra` (`VSmallRAll`) and `fc`
     (`FrameClosed`) fail. So the 17 order residuals are jointly inconsistent (`res30_hyps_false`), and every 🟡
     that depends on `std-has-inv` is an implication from a false statement. Closing more leaves of the present
     tree does not bring the goal closer until the invariant is changed.
   - The failing shape is a graft that the 86 sets do not contain. The candidates for weaker fields and the places
     that read the bound are in the points of [std-has-inv](std-has-inv/README.md).
   - Before editing, list the declarations that read `vra` and `fc` (reachability, as in
     `frame-holds/draft_deps3.lean`). Proofs that do not read them carry over.
   - In the same change: remove the six fields that nothing reads (`frame-unused`, removed with them;
     the declarations to edit are in `frame-holds/refactor.md`), and drop the field `pf.qr` of the seed bundle,
     which its only consumer does not need ([qr-no-switch](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qr-no-switch/README.md);
     a draft of the assembly is `qr-no-switch/draft_assembly_noqr.lean`).
   - Then restate [qn-dom-f](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qn-dom-f/README.md) and
     [vra-qn-dom](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-qn-dom/README.md), whose former forms were
     false at grafted standard matrices (both done on 2026-11-17, proved in the repaired forms).
   - State on 2026-11-17 (details in the points of [std-has-inv](std-has-inv/README.md)): the repaired invariant is
     in main (merge `9859baef`): `vra` is strong at the own level and `g ≤ B + Ω_s` below it, `fc` is `FrameDomW`.
     The full build is green. On the grafted family (162,926 standard matrices) every field of it and every input
     of the drop lemma holds. Done in the same step: `hVD` is restated as `VDomN`, the form its only user reads
     (0 failures on the family; leaf [v-dom](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/v-dom/README.md)), and
     `vra-qn-dom` is proved in the repaired form, so the top theorems `translation_order_res31` and
     `translation_surj_res41` no longer have the hypothesis `T2VRAQNDom`. Then `qn-dom-f` is proved in the
     repaired form (`FrameDomW` at the seed frame needs no bound on the components of `s′`), so the seed bundle loses
     the field `qnDomF`: top theorems `translation_order_res32`, `translation_surj_res42` (`V3TopQNF.lean`). Then
     `qr-no-switch`: the field `pf.qr` is not needed, and the hypothesis `hK6` (`C2Kids6`) is a theorem: top theorems
     `translation_order_res33`, `translation_surj_res43` (`V3TopQR.lean`). Last, `frame-unused`
     (codex task 11, `frame-holds/refactor.md`): `Inv3V3` lost the ten frame fields that only the old `HFrameV3`
     supplied (13 fields left), and `HFrameV3` is now the step statement `QNFrameInputsL` (`TP1LeafS`, `TPLoSX`,
     `AbsDSX`, `AbsUS` at a matrix with the invariant). **Step 1 is done**; the full build is green (1616 jobs).
2. **Assemble [lb-t2](eval-surjective/fsd-lower-bound/lb-t2/README.md)** (`HCntRoot2`). Done on 2026-11-16 by codex,
   checked here: `V3LbT2Asm.lean` (`LbT2Asm.hCntRoot2_of_leaves`, `LbT2Asm.hCntRoot2_res`) and the top theorem
   `translation_surj_res40`, which takes the leaves `c1-rules` and `c2-base` in place of `HCntRoot2`. `lb-t2` is 🟡.
3. **Measure every open leaf again on grafted matrices**, under the repaired invariant: besides the 86 sets, the
   test set `qn-dom-f/graft3_matrices.txt` (4,793 standard matrices; more with `qn-dom-f/graft3.py`) with its
   expansions, and the second generation `vra-copy-esc/gen2.py`. Restate or split the leaves that fail.
   - Why: the counterexample came from a shape that the sets miss, and several leaves were measured only on the
     sets. Already known: `VDomU`, the statement of [v-dom](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/v-dom/README.md),
     fails at 59 grafted matrices (measured by agent QN; not in Lean).
   - State on 2026-11-17: the grafted family (`tmp/inv/graft_family.pkl`, 162,926 standard matrices: the 4,793 of
     `graft3_matrices.txt`, their `M[2]`, `M[3]` and every prefix of `M[2]`) was run through the probes of the
     top hypotheses and of most leaves (`std-has-inv/probe_others_graft.py` and the logs named in the points of
     [std-has-inv](std-has-inv/README.md)). Two present statements fail: `VDomU` (restated as `VDomN`, 0 failures) and
     the leaf `fd-inputs` (`FDIn`, 480 components, while its parent `FDshAt` holds; `copyleaves_graft.log`). Every
     other statement measured has 0 failures, including the leaves `root-edge`, `moving-comps`, `copy-levels`,
     `c1-last-dom`, `c2-last-frame` and the surjectivity leaves `c1-rules`, `c2-base` (`surj_graft.log`). The drop
     leaves `hard-gap`, `bump-weak-src`, `bump-abs`, `upg-abs` (`dropleaves_graft.log`): their probes classify and
     find no failure, except that the route `UpgSide` of `upg-abs` fails at 59 instances that are vacuous for the
     lemma. Every open leaf has now been run on the family.
   - 2026-11-18: `fd-inputs` is restated as `FDInW` (0 failures on the family and on `ext1x_t2`, `expP_t2_C`, the whole `expP_t2`), and
     `hFD` is reduced to it in Lean: top theorems `translation_order_res36`, `translation_surj_res46` (`V3TopFDW.lean`).
   - 2026-11-19: the hypothesis `hVD` ([v-dom](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/v-dom/README.md), with its leaf `shifted-tail`) is not needed:
     its only consumer is closed by `VDomF`, the first field of `FDInW` (codex task 16). Top theorems
     `translation_order_res37`, `translation_surj_res47` (`V3TopVF.lean`).
     The same day the first field `KA` of `kag-prefix` (with its leaf `root-edge`) is not needed: case B of the transport
     is closed by `FDRootW`, the second field of `FDInW`, and `ka_split` (codex task 17). Top theorems
     `translation_order_res38`, `translation_surj_res48` (`V3TopKA.lean`), with `T2VRAK KG3` (`moving-comps`) in place of
     `T2VRAK KAG2P`. Then `C1Lit` is proved at a topped `c₀` along the sibling chain of decP (codex task 18), and `hSC` is
     replaced by `C1TopNoKid`, `C1LitU`, `C1LevT` and `T2VRASeedCLast2` (codex task 19): top theorems
     `translation_order_res39`, `translation_surj_res49` (`V3TopC1.lean`); the leaf `c1-last-dom` became a node with three
     narrower leaves. Finally `fd-inputs` is narrowed to `FDInWLow` by the term lemmas of `V3ACpFFDLow.lean` (codex task 20):
     top theorems `translation_order_res40`, `translation_surj_res50` (`V3TopFDLow.lean`). And `C1LitU` is proved from the shape
     fact `C1UntopShape` and decP (codex task 21): top theorems `translation_order_res41`, `translation_surj_res51`
     (`V3TopC1U.lean`).
   - 2026-11-20: `C1TopNoKid` is proved from `Inv3W` alone (every child of a topped column is a bump child; codex task 22,
     `V3C1NoKid.lean`). `C1UntopShape` is false (a 7-column standard matrix; 2,481 of the 5,794 untopped `c₀` of `std_b`),
     so the top theorems went back to `C1LitU` (`translation_order_res43`, `translation_surj_res53`, `V3TopC1LU.lean`).
     Then `C1LitU` is proved from `C1UntopPath` and `C1Keep` by carrying "argument or subscript" along the path from
     `q − 1` to `c₀` (codex tasks 23–26): top theorems `translation_order_res44`, `translation_surj_res54` (`V3C1Keep.lean`).
     Then `C1Keep` is proved from the stronger shape leaf `C1UntopPath2` and decP (codex tasks 27, 28): top theorems
     `translation_order_res46`, `translation_surj_res56` (`V3C1KeepBot2.lean`). The row rule `RowK` is proved for every standard
     matrix and gives the third part of `C1UntopPath2` (codex task 29): top theorems `translation_order_res47`,
     `translation_surj_res57` (`V3InvK.lean`). In case C2 the cut `C2QCutB` (leaf `c2-q-frame`) is proved by carrying the cut
     along the chain of changed calls (codex tasks 33, 34) from a path shape and the side conditions of the local cut lemmas:
     top theorems `translation_order_res48`, `translation_surj_res58` (`V3C2ChainAsm.lean`). The same cut gives both fields of the
     seed bundle `SeedVFResV3R22Q` with `hBXU2` and `hSib3`, so the hypothesis `hVF21` is dropped: top theorems
     `translation_order_res49`, `translation_surj_res59` (`V3TopNoVF.lean`). The side-condition leaf `C2ChainSides` turned out
     false (its quantifier also covered the link out of the middle column of a bump link, where `s′ ≤ v_M(j)` fails), so
     `res48`–`res51` had a false hypothesis. The side conditions now sit on the links of the path derivation, and the two C2
     leaves became one, `c2-chain-path` (codex task 38); on the way the root fields, `v` at the links and the level were proved
     (codex tasks 36, 37, 39): top theorems `translation_order_res53`, `translation_surj_res63` (`V3C2Level.lean`). Then `earlier`, the
     list structure of the bump fields and the step condition were reduced further (codex tasks 40–43), down to `RightEnd`,
     `AccLeP` and the bump value fields: top theorems `translation_order_res57`, `translation_surj_res67` (`V3C2StepCore.lean`).
     Then `RightEnd` by carrying an end cut and `AccLeP` for a low last summand (codex tasks 44–46): top theorems
     `translation_order_res59`, `translation_surj_res69` (`V3C2AccLe.lean`). Then the path shape was put into the leaf (counted links
     only, or the one bump link `BumpOne`), and the bump value fields were proved at that link (`V3C2BumpOne.lean`): top theorems
     `translation_order_res60`, `translation_surj_res70`. That shape is false too: `q − 1` can lie below a later uncounted child of
     `r` (a 22-column standard matrix, found by grafting), and the children of `r` from a topped `c₀` to `q` form a sibling chain
     of bump blocks. Along that chain the values are explicit and the cut was proved directly (`V3C2Sib.lean`): top theorems
     `translation_order_res61`, `translation_surj_res71`. Last, `AccLePHi` was reduced to two shape facts (`V3C2AccHi.lean`): top
     theorems `translation_order_res62`, `translation_surj_res72`. In the topped case the sibling chain was then assembled from the
     C1 lemmas of `decP` and the single children of its blocks (`V3C2Take.lean`): top theorems `translation_order_res63`,
     `translation_surj_res73`; the child of the bump child is single by `SibDec` and `BumpLeaf`: top theorems
     `translation_order_res64`, `translation_surj_res74`; the bump child is the only child by the structural fact `BumpOnly` (new leaf
     `bump-only`): top theorems `translation_order_res65`, `translation_surj_res75`. On 2026-12-11 `BumpOnly` was proved
     (`V3C2BumpOnlyStd.lean`, from `S1_std`): top theorems `translation_order_res66`, `translation_surj_res76`. The leaf
     `c1-untop-path` was found false (`V3C1LinksCex.lean`, a standard 18-column matrix), so `res47`–`res67` and `res57`–`res77`
     rest on a false hypothesis; `C1LitU` was then proved directly along the jump path (`V3C1Jump.lean`): top theorems
     `translation_order_res68`, `translation_surj_res78`, without `hP` and `hBO`. On the same day `C1LevT` was replaced by `C1LevTM`, the same statement with the path levels taken in `M` in
     place of `M[n]` (`V3C1LevM.lean`, `c1LevT_of_M`): top theorems `translation_order_res69`, `translation_surj_res79`. Then
     `C1LevTM` was reduced to the frame-local `C1AncRwV` (a rewrite in `M` at a counted frame above `r` is a rewrite in `M.take x`;
     `V3C1LevA.lean`, `c1LevTM_of_ancV`, `anc_frame_take`): top theorems `translation_order_res70`, `translation_surj_res80`; and its
     subscript part was proved, leaving `C1AncRwY` (`B < y ⇒ B < y′` for the arguments of `o_M(c)`, `o_T(c)`; `c1AncRwV_of_Y`):
     top theorems `translation_order_res71`, `translation_surj_res81`. These forms are false (2026-12-11: on a standard matrix of
     15 columns the frame of `r` at the root rewrites in `M` and ties in `M.take x`). `C1LevT` and `C1LevTM` were restated with
     the alternative `C1DomAt` (the conclusion of `QVRAt` at the level), which the lit route uses directly: top theorems
     `translation_order_res73`, `translation_surj_res83` (`V3C1LevX.lean`). With `C1Lit` without its level premise
     (`c1LitA_holds`), `C1LevTM` reduces to the closedness of `X₁` at the path levels of `r` in `M` that are not levels in
     `M.take x` (`C1X1ClM`, `c1LevTM_of_cl`): top theorems `translation_order_res74`, `translation_surj_res84`. That
     closedness follows from `X₁ ⊴ Y` for the argument `Y` of `o_M(r)` (`C1X1Lhd`; `path_arg` in `M` and Buchholz's
     Lemma 3.4, `c1X1ClM_of_lhd`): top theorems `translation_order_res75`, `translation_surj_res85` (`V3C1X1Lhd.lean`).
     And `X₁ ⊴ Y` follows from a chain of frames below `r` that ends at `o_T(b) ⊴ o_M(b)` (`C1ArgCh`, `argCh_lhd`):
     top theorems `translation_order_res76`, `translation_surj_res86` (`V3C1ArgCh.lean`). The fields of the chain that the
     drop gives (the same `v` and earlier values, the rewrite in `M` from the one in `T`, `⊴` from `PO` when the argument
     of `o_T(b)` is not `0`) are proved (`argCh_of_W`), leaving `C1ArgChW`: top theorems `translation_order_res77`,
     `translation_surj_res87` (`V3C1ArgW.lean`). The counted children of `M.take x` along the chain agree with those of
     `M` (`cl_C`, `cl_take_C`; the chain never reaches `q`), leaving `C1ArgChM`: top theorems `translation_order_res78`,
     `translation_surj_res88` (`V3C1ArgM.lean`). The argument `Y` of `o_M(r)` is high (`y_high`, with `decP` of the seed
     relations), leaving the chain alone, `C1ArgChY`: top theorems `translation_order_res79`, `translation_surj_res89`
     (`V3C1ArgY.lean`). The rewrites in `M.take x` follow from those in `M` (`trig_take_of_lt`; at a `lo` frame the state
     is below the argument in `T` by `lo_state_lt`), leaving `C1ArgChY3`, the chain read in `M`: top theorems
     `translation_order_res81`, `translation_surj_res91` (`V3C1ArgY3.lean`; the narrower `C1ArgChY2` of
     `translation_order_res80`, `translation_surj_res90` is false). The shapes of the arguments at the rewriting
     frames are proved from below (`argY3_of_Z`), leaving `C1ArgChZ`, the chain down to the first frame that does not
     rewrite in `M`: top theorems `translation_order_res82`, `translation_surj_res92` (`V3C1ArgZ.lean`). The field of
     `nn` about `v(b)` follows from the drop being strong (`c1_drop_strong`: `deps_lhd_gen` on the closure of the calls
     that depend on `v(q)`, with the absorption proved at `q` and off that closure), leaving `C1ArgChZ2` and the
     absorption `C1AbsW` at the other columns of the closure: top theorems `translation_order_res83`, `translation_surj_res93` (`V3C1Strong.lean`).
     The level field of `nn` is narrowed to `P_1(b)` (`c = P_1(b)`, or row 2 of `b` is `0` and `P_1(b) = r`); the
     values follow from the chain (`v` does not decrease along it), the upgrade targets (`c₀` or a later child of
     `r` up to `q`, `c1_upg_target`), their columns (`c1_child_col`) and `HSibColV3`, leaving `C1ArgChZ4`: top
     theorems `translation_order_res84`, `translation_surj_res94` (`V3C1ArgZ4.lean`). The level field also allows
     `v_T(b) = v_M(b)`. Every child of `r` has `P_1 = r` (`c1_par1_child`), so the level field holds at the first
     frame `(r, c₀)`, leaving `C1ArgChZ5` (the chain from `c₀` after a first frame that rewrites, with the field
     `B_M < arg_T(c₀)` of that frame): top theorems `translation_order_res85`, `translation_surj_res95`
     (`V3C1ArgZ5.lean`). A counted child `b` of `c` with row 2 nonzero has `P_1(b) = c` (`par1_of_rowJ`, from
     `RowJ`), and at row 2 equal to `0` without an upgrade the field of `ArgChZ2` holds (there is no target), leaving
     `C1ArgChZ7` (the level field only where `b` upgrades with row 2 equal to `0`): top theorems
     `translation_order_res87`, `translation_surj_res97` (`V3C1ArgZ6.lean`, `V3C1ArgZ7.lean`). Off
     `D = DepS M {v(q)}` the values of `T` and `M` agree without the absorption (`c1_off`), and a column of `D` with
     row 2 equal to `0` other than `q` upgrades to `q` (then `P_1 = r`) or to `b + 1` inside `D`
     (`c1_depv_e2zero`), leaving `C1ArgChZ8` (the level field only where `b` upgrades to `b + 1` with `v(b + 1)` in
     `D`; 0 such stops in the eleven sets): top theorems `translation_order_res88`, `translation_surj_res98`
     (`V3C1ArgZ8.lean`). That last case is proved too (`lev_field_Z9`): `b + 1` is a child of `m = P_1(b)`; `m` is
     `c`, or `r`, or a column of the chain above `c` whose child `c'` on the path to `b` has the column of `b + 1`
     (`R1S`, `SibDec`, `Z2`), so `v(b + 1) ≤ v(c') ≤ v(c)` (`sibColW_far`). The chain has no level field, leaving
     `C1ArgChZ9` (only the field `B_M < arg_T(b)` of the frames that rewrite): top theorems
     `translation_order_res89`, `translation_surj_res99` (`V3C1ArgZ9.lean`). In case C2 the field `hiSame` of the
     path follows from the shape field `hiShape` (`d` has the column of `b`, `b` upgrades to its parent `a`,
     `CL(d) ≠ []`; `upg_eq_of_sib_col`, `v_upg_eq`): leaf `C2ChainPathR16`, top theorems `translation_order_res90`,
     `translation_surj_res100` (`V3C2HiShape.lean`). Such a link is always the first one out of `c₀`, and the shape
     follows from `P_1(b) = P_1(d) = r` (`c0_child_col`, `upg_of_anc_target`): leaf `C2ChainPathR17` (field `hiPar`:
     `a = c₀`, `P_1(b) = P_1(d) = r`, `CL(d) ≠ []`), top theorems `translation_order_res91`,
     `translation_surj_res101` (`V3C2HiPar.lean`). `RootHiSame` follows from `col(d) = col(c₀)`, row 2 nonzero and
     `bumpW(d) = bumpW(c₀)` (`v_eq_of_sib_bumpW`): leaf `C2ChainPathR18` (`RootHiBW`), top theorems
     `translation_order_res92`, `translation_surj_res102` (`V3C2RootBW.lean`). The bump subtrees of `d` and `c₀` are
     copies, and copied subtrees have the same values (`subCopy_val`, induction on the ranks): leaf `C2ChainPathR19`
     (the shape `RootHiCopy`), top theorems `translation_order_res93`, `translation_surj_res103` (`V3SubCopy.lean`).
4. **Prove the leaves**, in groups that share material:
   - surjectivity: `c1-rules`, `c2-base`;
   - `t = 0`: `abs-weak`, `s2-comp`, `s2-seed-abs`, `s3-comp`, `s3-seed-abs`;
   - `t = 1`: `t1-qr-inputs`, `keep-upg`, `qn-bad-calls`, `qn-closure-frames`, `qn-carry`;
   - over all standard matrices: `frame-qn`, `frame-leaf`, `hard-gap`, `bump-weak-src`, `bump-abs`, `upg-abs`;
   - `t = 2`: `t2-seed-facts`, `t2-absorb`, `c2-chain-path`; `fd-inputs`,
     `moving-comps`; `c1-arg-chain`, `c1-drop-abs`, `c2-last-frame`, `copy-levels`.
5. **Goal.** When no 🚨 and no ❌ is left, the two top theorems have no hypothesis, and `eval` is an order
   isomorphism.

### Open lemmas

Every open leaf of the tree, in the order of the steps. "3 → 4" means: measure it again in step 3, prove it in
step 4.

| Step | Lemma | Tried | What is known |
|---|---|---|---|
| 3 → 4 | [c1-rules](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/bump-c/c1-rules/README.md) | 🧭 | Two frame rules of the flow from `q` (`C1RuleCA`, `C1RuleBA`), about `A` and `A.take x`; about 86,000 rule instances, 0 failures. One frame lemma proved (`c1RuleC_frame`) |
| 3 → 4 | [c2-base](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/bump-c/c2-base/README.md) | ❔ | The relation at the base `(o, r)` in case C2; 4,080 pairs, 0 failures. First a value theorem `X_n = sh^(n−1)(X_1)` for C2 |
| 3 → 4 | [abs-weak](std-has-inv/expand-t0-keeps-inv/t0-absorb/abs-weak/README.md) | ❔ | `T0AbsWeakRes4`; on a sample of 534,616 matrices the bad shape `BadShape1` holds at all 23 columns where the absorption fails |
| 3 → 4 | [s2-comp](std-has-inv/expand-t0-keeps-inv/t0-seeds/s2-weak/s2-comp/README.md) | ⛔ | `T0S2CompW`, about `M` and `M.take x`; 9,388 weak configurations, 0 failures. The sum-level form is reduced to it in Lean |
| 3 → 4 | [s2-seed-abs](std-has-inv/expand-t0-keeps-inv/t0-seeds/s2-weak/s2-seed-abs/README.md) | ❔ | `T0SeedAbsGW`; the premise has no instance in the sets, so the statement is untested |
| 3 → 4 | [s3-comp](std-has-inv/expand-t0-keeps-inv/t0-seeds/s3-weak/s3-comp/README.md) | ⛔ | `T0S3CompW`, about `M` and `M.take x`; 914 weak configurations on the 79 sets, 0 failures |
| 3 → 4 | [s3-seed-abs](std-has-inv/expand-t0-keeps-inv/t0-seeds/s3-weak/s3-seed-abs/README.md) | ❔ | `T0SeedAbsPW`; one instance of the premise (38 columns), where it holds because the window is empty |
| 3 → 4 | [t1-qr-inputs](std-has-inv/expand-t1-keeps-inv/t1-qr-inputs/README.md) | ⛔ | Examined field by field (`ua`, `loc` (a)–(e), `vsf`) with their consumers; 0 failures. No Lean reduction; the blocked routes are in its README |
| 3 → 4 | [keep-upg](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/qn-upg-parent/keep-upg/README.md) | 🧭 | `KeepUpg` (or `EqUpg`): 0 exceptions on 7,116,382 matrices. Narrowed on 2026-11-20 to `KeepRow2` (a keep frame has row 2 of `i` nonzero; the structural part `upg_of_shape` and `e1(c) = e1(i)` are proved, codex tasks 30–32). A non-standard matrix with every audited field violates `KeepUpg`, so a value argument or a new carried field is needed |
| 3 → 4 | [qn-bad-calls](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/qn-bad-calls/README.md) | ⛔ | Only the field `window` is left; bad calls occur only in `graftQ1`–`Q3`. The one idea tried is false |
| 3 → 4 | [qn-closure-frames](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/qn-closure-frames/README.md) | ❔ | The field `rest` with a bad call at the seed; vacuous without bad calls (proved) |
| 3 → 4 | [qn-carry](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/qn-carry/README.md) | ❔ | The field `carry` with a bad call at the seed; proved without bad calls (`carry_clean`) |
| 3 → 4 | [frame-qn](std-has-inv/frame-holds/frame-qn/README.md) | ❔ | Three fields of one kind (a term below `X` is not in `[fsD(X, seed), X)`); 0 failures on 528,081 frames. The instances that are facts about terms are proved (`V3AFrTerm`, `V3AFrHole`) |
| 3 → 4 | [frame-leaf](std-has-inv/frame-holds/frame-leaf/README.md) | 🧭 | Follows from the sum-prefix shape `TP1LeafPfx` (`tp1LeafG_of_pfx`, proved); all 2,234 measured leaf pairs have this shape. The shape is not proved |
| 3 → 4 | [hard-gap](std-has-inv/drop-keeps-inv/hard-gap/README.md) | ⛔ | Narrowed to a tail form (`hard_tail`, `hard_sub`, green). False term forms were found: the relation at `cs` alone gives neither part of the tail residual |
| 3 → 4 | [bump-weak-src](std-has-inv/drop-keeps-inv/bump-weak-src/README.md) | ❔ | Most cases proved; left: `WeakCSUpg` (166 instances, one fixed shape) and the deep shape, which on paper does not occur (not in Lean) |
| 3 → 4 | [bump-abs](std-has-inv/drop-keeps-inv/bump-abs/README.md) | ❔ | Proved below `ε_0` and for the lost leaf bump child; the residual `BumpAbsR` has 991 instances, 0 failures |
| 3 → 4 | [upg-abs](std-has-inv/drop-keeps-inv/upg-abs/README.md) | ❔ | Proved below `ε_0` and when `V` is a prefix of `v(P_0(x − 1))`; the stronger single form `UpgSide` holds in all 106,944 instances |
| 3 → 4 | [t2-seed-facts](std-has-inv/expand-t2-keeps-inv/t2-below/t2-seed-facts/README.md) | 🧭 | The four seed fields follow from one relation `SeedRelN` (proved); in case sv reduced to `SVFs2` about `M` and `M.take x`; 0 failures |
| 3 → 4 | [t2-absorb](std-has-inv/expand-t2-keeps-inv/t2-below/t2-absorb/README.md) | ❔ | Needed only at bump-type columns whose bump term goes down; 4,799,784 column instances measured, 0 failures |
| 3 → 4 | [c2-chain-path](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/c2-q-frame/c2-chain-path/README.md) | 🧭 | `C2ChainPathR14` (2026-11-20): nothing in the topped case (the sibling chain is assembled from proved lemmas and `BumpOnly`, proved 2026-12-11), or a counted path from `c₀` to `q − 1` with `hiSame` and `RootHiSame` (shape facts; `AccLePHi` is reduced to them; the third shape fact `tgt` follows from the path, proved 2026-12-11, `V3C2Tgt.lean`, top theorems `res72`, `res82`); replaces the false `C2ChainSides`, `C2ChainShape` and `C2ChainPathR9` (`q − 1` can lie below a later uncounted child of `r`). Proved the same day (codex tasks 36–46, `V3C2BumpOne.lean`, `V3C2Sib.lean`): every side condition, the cut along the sibling chain, and `AccLePHi` from `hiSame`, `RootHiSame`. Left: the shape facts; 12,298 C2 matrices, 0 failures. On 2026-12-11 `hiSame` was reduced to the shape field `hiShape` (`d` has the column of `b`, `b` upgrades to its parent `a`, `CL(d) ≠ []`; 2,018 instances, 0 failures; `V3C2HiShape.lean`, top theorems `res90`, `res100`), and then to `hiPar` (`a = c₀`, `P_1(b) = P_1(d) = r`, `CL(d) ≠ []`; 2,056 links, 0 failures; `V3C2HiPar.lean`, top theorems `res91`, `res101`); at the 1,049 root steps of `RootHiSame`, `d` and `c₀` have the same column, `P_1` and `bumpW`, and `RootHiSame` was reduced to that (`RootHiBW`: `col(d) = col(c₀)`, row 2 nonzero, `bumpW(d) = bumpW(c₀)`; 1,087 root steps, 0 failures; `V3C2RootBW.lean`, top theorems `res92`, `res102`), and then to the shape `RootHiCopy` (the bump subtrees of `d` and `c₀` are copies; `subCopy_val`; 1,087 root steps, 0 failures; `V3SubCopy.lean`, top theorems `res93`, `res103`). The copies hold only in the C2 frame (the same local shape fails outside it); a candidate route is `SibSubDec` (sibling subtrees do not increase as column sequences; 8,886,361 pairs, 0 failures) with `seq(c₀) ≥ seq(d)` from the premise (not known); under the premise the last two counted children have equal subtrees both at `r` (1,121 root steps) and at `c₀` (2,074 links), so one statement covers `hiPar` and `RootHiCopy`. The C1 analogue of the counted path (`C1UntopLinks`) is false at 18 columns (`V3C1LinksCex.lean`); a search near that matrix found no C2 failure |
| 3 → 4 | [fd-inputs](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/fd-shift/fd-inputs/README.md) | ❔ | `FDInWLow` (narrowed 2026-11-19, codex task 20, from `FDInW` of task 15): below `V`, the absorbed summands of `V′` and the lost components of `V`. It replaces `hFD`, `hVD` and the first field of `KAG2P` (top theorems `res40`, `res50`). Left on three sets: 105 components of field 1 (`ext1x_t2`), field 2 never reaches a lost component; `FDInW` itself had 0 failures also on the whole `expP_t2` |
| 3 → 4 | [moving-comps](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/kag-prefix/moving-comps/README.md) | ⛔ | `KG3`, a restriction of `KG2` (0 failures on the 86 sets); no route found |
| 3 → 4 | [c1-arg-chain](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom/c1-lev-t/c1-arg-chain/README.md) | ❔ | `C1ArgChZ9` (taken since 2026-12-11 by `translation_order_res89`, `translation_surj_res99`, and by the later top theorems up to `translation_order_res93`, `translation_surj_res103`): the chain from `c₀` after a first frame `(r, c₀)` that rewrites, with only the field `B_M < arg_T(b)` at the frames that rewrite with `pre` nonempty and both arguments high (36 frames in the eleven sets, all first frames, all with `pre = [d]`, `CL(d) = []`, so the field reads `Ω_{v(d)} < arg_T(c₀)`; like the fields of `frame-qn`, it says that a term below `arg_M(c₀)` is not in `[arg_T(c₀), arg_M(c₀))`). On the 24,117 grafts the first subscript of `arg(c₀)` is `v(e)` for one column `e` under `c₀`, in `M` and in `T`; the field is a statement about the drop only where `v(e)` drops (6,375), and there it reads "`v(d)` is not in `[bumpW_T(e), bumpW_M(e))`", the form of `C1AbsW` (2026-12-11). The level field is proved (`lev_field_Z9`). Before: `C1ArgChZ8`, as `C1ArgChZ7` below, with the level field only where `b` upgrades to `b + 1` and `v(b + 1)` is in `D = DepS M {v(q)}` (off `D` the value is kept, `c1_off`; in `D` the target is `q` or `b + 1`, `c1_depv_e2zero`); no stop of the eleven sets is of this kind. `C1ArgChZ7`: the chain `ArgChZ7` from `c₀` after a first frame `(r, c₀)` that rewrites, with the field `B_M < arg_T(c₀)` of that frame (at a first frame that does not rewrite the level field holds: every child of `r` has `P_1 = r`, `c1_par1_child`). `ArgChZ7` asks the level field only where `b` upgrades with row 2 equal to `0` (`v_T(b) = v_M(b)`, `P_1(b) = c` or `P_1(b) = r`): at row 2 nonzero `P_1(b) = c` by `RowJ` (`par1_of_rowJ`), and without an upgrade there is no target. Measured: at such stops `b` upgrades to `q` (1,803) or `c₀` (49), and `P_1(b) = r`. Before: `ArgChZ4`, the chain of frames of `C1ArgChZ` below `r` without its field `v_T(b) ⊴ v_M(b)` (`c1_drop_strong`), with the level field narrowed to `P_1(b)`: at the last frame `v_T(b) = v_M(b)`, or `c = P_1(b)`, or row 2 of `b` is `0` and `P_1(b) = r`. The values follow (`argZ2_of_Z4`: `v` does not decrease along the chain; `b` upgrades only to `c₀` or a later child of `r` up to `q`, `c1_upg_target`; these have the column of `q`, `c1_child_col`; `HSibColV3`). Left besides that field: `B_M < arg_T(b)` at the `tt` frames with `pre` nonempty and both arguments high (1, 1, 34 frames in `descA_unt`, `descA_l15`, `std_b`, all first frames `(r, c₀)`). 0 failures on the C1 matrices of eleven sets |
| 3 → 4 | [c1-drop-abs](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom/c1-lev-t/c1-drop-abs/README.md) | ❔ | `C1AbsW` (taken by the same top theorems): the absorption `AbsAt` of the drop `M.take x` of a C1 matrix at the columns `i ≠ q` of `D = DepS M {v(q)}` with rows 1 and 2 nonzero (at `q` and off `D` it is proved). On the eleven sets the premise never holds at `i ≠ q`: at the 247,376 columns whose bump term changes, no summand of `v(P_1 i)` lies between the two bump terms. The drop inputs give it only with a weak alternative (`BumpAbsCB2`) |
| 3 → 4 | [c2-last-frame](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c2-last-frame/README.md) | ❔ | 922 pairs, 0 failures; not reducible to `M` alone in the way of `c1-last-dom`. No proof attempted |
| 3 → 4 | [copy-levels](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-copy-esc/esc-with-vra/copy-levels/README.md) | ❔ | Which frames rewrite along the path; 184,452 + 190,795 pairs, 0 exceptions. Reduced in Lean to two narrower residuals: the path levels of the copy root (`T2VRACopyLevRt2`) and an unguarded column below a guarded one (`T2VRACopyLevU`) |

## Tree

Marks:

- ✅ proved in Lean with no open hypothesis below it.
- 🟡 reduced: proved in Lean from other lemmas of this tree that are still open. These are its children, or the
  lemmas named under "Depends on" in its `## Tree`. A 🟡 lemma without 🚨 descendants has no work left in its
  own directory.
- 🚨 open: not proved. In Lean it is a hypothesis of the top theorems, or it is not stated yet.
- ❌ false: refuted in Lean by a counterexample. Its README says where it fails and what may replace it. A 🟡
  lemma that depends on a ❌ lemma is an implication from a false statement: it gives nothing until the ❌ lemma
  is replaced by a true one.

The whole tree (every other README lists only its direct children):

- ✅ [eval-defined](eval-defined/README.md) — `eval(M)` is defined for every standard `M ≠ SRO`
- 🟡 [std-has-inv](std-has-inv/README.md) — every standard `M` (`≠ SRO`, `≠ []`) carries the value invariant `Inv3V3`, and `eval(M[n]) < eval(M)`
  - ✅ [base-has-inv](std-has-inv/base-has-inv/README.md) — `SRO[n]` has the invariant
  - 🟡 [frame-holds](std-has-inv/frame-holds/README.md) — the frame facts of the step `t = 1`, `q ≠ r` hold at every standard matrix with the invariant (`HFrameV3`)
    - 🚨 [frame-qn](std-has-inv/frame-holds/frame-qn/README.md) — the three fields of the frame `t = 1`, `q ≠ r` hold at every standard matrix (`HFrameQN`)
    - 🚨 [frame-leaf](std-has-inv/frame-holds/frame-leaf/README.md) — the limit leaves of a cut satisfy `s < fsD(k, η)` at every standard matrix (`HFrameLeaf`)
  - 🟡 [drop-keeps-inv](std-has-inv/drop-keeps-inv/README.md) — the inputs of the drop lemma hold at the last column of every standard matrix (`HDropInputsV3`)
    - ✅ [vst-from-drop](std-has-inv/drop-keeps-inv/vst-from-drop/README.md) — the input `vst` (`VSmallNew`) follows from the drop conclusion at the child and `VSmallF` of `M`
    - 🚨 [hard-gap](std-has-inv/drop-keeps-inv/hard-gap/README.md) — in a rewriting frame whose child lowers its high part, the components of the new argument above the old child are at most the new state (`HHardGap`)
    - 🚨 [bump-weak-src](std-has-inv/drop-keeps-inv/bump-weak-src/README.md) — there is no deep weak source under a bump child when `x` is a counted child, and a weakly changed `v′` has the weak component condition at a bump-type column and at an upgrade source (`HBumpWeakSrc`)
    - 🚨 [bump-abs](std-has-inv/drop-keeps-inv/bump-abs/README.md) — at a bump term that changes, above `ε_0` and outside the lost leaf bump child, the summands of `v(P_1 i)` are absorbed by `◁`, or the weak route holds (`HBumpAbs`)
    - 🚨 [upg-abs](std-has-inv/drop-keeps-inv/upg-abs/README.md) — at the lost upgrade of `x − 1`, above `ε_0`, the summands of `v(P_1(x − 1))` are absorbed by `◁`, or the weak condition holds (`HUpgAbsC`)
  - 🟡 [expand-t0-keeps-inv](std-has-inv/expand-t0-keeps-inv/README.md) — the expansion of type `t = 0` keeps the invariant and lowers the value
    - 🟡 [t0-absorb](std-has-inv/expand-t0-keeps-inv/t0-absorb/README.md) — the absorption input of `t = 0` (`T0AbsWU`)
      - ✅ [bump-mono](std-has-inv/expand-t0-keeps-inv/t0-absorb/bump-mono/README.md) — the values of the calls before `r` grow from `M.take x` to `M[n]` (`t0_mono_eng`, `t0_mono_base`)
      - 🚨 [abs-weak](std-has-inv/expand-t0-keeps-inv/t0-absorb/abs-weak/README.md) — at a column where the drop-side absorption fails: `AbsAt` in `M[n]` or one of the two shapes (`T0AbsWeakRes`, `T0AbsWeakRes4`)
      - ✅ [not-bump-kid](std-has-inv/expand-t0-keeps-inv/t0-absorb/not-bump-kid/README.md) — the parent of a bad column is not a bump child (`NotBumpKidXU`, `notBumpKidXU_struct`)
    - 🟡 [t0-seeds](std-has-inv/expand-t0-keeps-inv/t0-seeds/README.md) — the values around `g = P_0(r)` drop by `◁` in `M[n]` (`T0SeedsN`)
      - ✅ [s1-node](std-has-inv/expand-t0-keeps-inv/t0-seeds/s1-node/README.md) — S1: `o(g)` drops as a node with `RClaimU` when `r` is a counted child of `g` (`t0_S1_step`)
      - 🟡 [s2-weak](std-has-inv/expand-t0-keeps-inv/t0-seeds/s2-weak/README.md) — S2 when a child of `r` changes weakly in `M.take x`, or the drop-side absorption fails at `g` (`T0SeedS2R`)
        - 🚨 [s2-comp](std-has-inv/expand-t0-keeps-inv/t0-seeds/s2-weak/s2-comp/README.md) — the components of `v_τ(k)` at a weakly changed child `k` of `r` are `0` or at most components of `v_M(k)` (`T0S2CompW`)
        - 🚨 [s2-seed-abs](std-has-inv/expand-t0-keeps-inv/t0-seeds/s2-weak/s2-seed-abs/README.md) — where the drop-side absorption fails at `g` (with `r` its bump child), still `AbsAt M M[n] g` (`T0SeedAbsGW`)
      - 🟡 [s3-weak](std-has-inv/expand-t0-keeps-inv/t0-seeds/s3-weak/README.md) — S3 when the drop at `r` is weak, or the drop-side absorption fails at `p` (`T0SeedS3R`)
        - 🚨 [s3-comp](std-has-inv/expand-t0-keeps-inv/t0-seeds/s3-weak/s3-comp/README.md) — at a weak drop at `r`, the components of `v_τ(r)` are `0` or at most components of `v_M(r)` (`T0S3CompW`)
        - 🚨 [s3-seed-abs](std-has-inv/expand-t0-keeps-inv/t0-seeds/s3-weak/s3-seed-abs/README.md) — where the drop-side absorption fails at `p` (with `g` its bump child), still `AbsAt M M[n] p` (`T0SeedAbsPW`)
  - 🟡 [expand-t1-keeps-inv](std-has-inv/expand-t1-keeps-inv/README.md) — the expansion of type `t = 1` keeps the invariant and lowers the value
    - 🚨 [t1-qr-inputs](std-has-inv/expand-t1-keeps-inv/t1-qr-inputs/README.md) — the local inputs of `t = 1`, `q = r` (`HQRInputsStepV3`)
    - 🟡 [t1-qn-inputs](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/README.md) — the local inputs of `t = 1`, `q ≠ r` (`HQNInputsV3`)
      - 🟡 [qn-upg-parent](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/qn-upg-parent/README.md) — if some `v` call of `D` has the bump term `o(r)`, and `o(P_0 r)` is in `D` and equals `o(r)`, then `r` upgrades to `P_0(r)` (`upgR`, `QnUpgR`)
        - 🚨 [keep-upg](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/qn-upg-parent/keep-upg/README.md) — a frame that keeps the argument of a counted child at the subscript of the column is the frame of a child that upgrades to the column (`KeepUpg`)
      - 🚨 [qn-bad-calls](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/qn-bad-calls/README.md) — with a bad call at the seed level: the window summands at a bad call are `◁ A` (`window`)
      - 🚨 [qn-closure-frames](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/qn-closure-frames/README.md) — with a bad call at the seed level: the three conditions at the frames of the closure of the bad calls in `M[n]` (`rest`, `ResT1Bv`)
      - 🚨 [qn-carry](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/qn-carry/README.md) — with a bad call at the seed level: the 8 carried fields and the order of the roots at `M[n]` (`carry`, `StepT1Carry`)
  - 🟡 [expand-t2-keeps-inv](std-has-inv/expand-t2-keeps-inv/README.md) — the expansion of type `t = 2` keeps the invariant and lowers the value
    - 🟡 [t2-below](std-has-inv/expand-t2-keeps-inv/t2-below/README.md) — the seed columns of `M[n]` before `x` (`T2BelowAtV3U2`)
      - 🚨 [t2-seed-facts](std-has-inv/expand-t2-keeps-inv/t2-below/t2-seed-facts/README.md) — at the seed `r` of every `M[n]`: the relation `SeedRelN` between the arguments of `o_M(r)` and `o_N(r)` (in the case sv the base and the shift of a fundamental sequence, `SVFs2`); in the case C also the decrease of the counted children of `r` (`T2BelowSeedAtI`)
      - 🚨 [t2-absorb](std-has-inv/expand-t2-keeps-inv/t2-below/t2-absorb/README.md) — the absorption input of `t = 2` with `bnd = x`, at the columns whose bump term goes down (`T2BelowAbsAtW`)
    - 🟡 [t2-seed-frames](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/README.md) — the frames of the seed column in every `M[n]` (`SeedVFResV3R21`)
      - ✅ [qr-no-switch](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qr-no-switch/README.md) — case qr: the seed bundle needs no field `pf.qr` (the statement `QRNoSwitchD` is not needed)
      - 🟡 [c2-root-frames](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/README.md) — case C2: the frames of `r` in every `M[n]` satisfy the seed properties (`SeedFr QPF`, `SeedFr QVF`)
        - 🟡 [c2-q-frame](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/c2-q-frame/README.md) — case C2: the state before `q` in `M[n]` is the state of `r` in `M` with one subterm replaced (`C2QCutB`)
          - ✅ [bump-only](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/c2-q-frame/bump-only/README.md) — every standard matrix: a bump child whose child reaches the row 1 of its parent is the only child of the parent (`BumpOnly`)
          - 🚨 [c2-chain-path](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/c2-q-frame/c2-chain-path/README.md) — case C2: if `c₀` is not topped, the path from `c₀` down to `q − 1` is counted links only (whose targets other than `q − 1` have counted children), and at a high last summand with earlier counted children the last of them has the subscript of the target (`C2ChainPathR14`; the top theorems take `C2ChainPathR15`, where the part on the targets is proved)
      - ✅ [qn-dom-f](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qn-dom-f/README.md) — case qn: `FrameDomW` at the seed frame of `q` in `M[n]`, from the shape of `o_N(q)` (no bound on the components of `s′`)
    - ✅ [c2-kids](std-has-inv/expand-t2-keeps-inv/c2-kids/README.md) — case C2: the values of the counted children of `r` in `M[n]` (`C2Kids6`)
    - 🟡 [c2-root-rel](std-has-inv/expand-t2-keeps-inv/c2-root-rel/README.md) — case C2: the argument of `o(r)` built from all counted children does not grow (`T2C2RootRel4`)
    - 🟡 [sibling-v-le](std-has-inv/expand-t2-keeps-inv/sibling-v-le/README.md) — for adjacent same-column siblings `u < w`, `v(w) ≤ v(u)` (`HSibColV3`)
      - 🟡 [step-mono](std-has-inv/expand-t2-keeps-inv/sibling-v-le/step-mono/README.md) — at an expansion step the values before the last column do not grow: `v_N(i) ≤ v_M(i)` for `i < x` (`StepMonoV3`)
      - 🟡 [pair-before-copies](std-has-inv/expand-t2-keeps-inv/sibling-v-le/pair-before-copies/README.md) — at a step of type `t = 1` with `P_0(x) ≠ P_1(x)`, for a sibling pair of `M[n]` before the copies, `v_N(w) ≤ v_M(w)` (`StepMonoSib1N`)
      - 🟡 [pair-in-copies](std-has-inv/expand-t2-keeps-inv/sibling-v-le/pair-in-copies/README.md) — at a step of type `t = 1`, for a sibling pair of `M[n]` that reaches the copies, `v_N(w) ≤ v_N(u)` (`SibCopyU1`)
    - 🟡 [t2-copy-frames](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/README.md) — the frames of the copies in `M[n]` satisfy the component conditions
      - 🟡 [fd-shift](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/fd-shift/README.md) — `FrameDom` is preserved by the shift at each real copy frame (`FDshAt`)
        - 🚨 [fd-inputs](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/fd-shift/fd-inputs/README.md) — at a rewriting copy frame, below `V`, the components of the summands of `V′` absorbed at the base of the descent, and the components of `V` lost in `V′` that bound a component of the state or of `s` above `B + Ω_s`, are dominated in `f(a)` (`FDInWLow`)
      - ✅ [vra-qn-dom](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-qn-dom/README.md) — case qn: the components of `s′ = v_N(q)` at the levels of `r`, in the form of the repaired `vra` (`T2VRAQNDomN`)
      - 🟡 [vra-seed-c](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/README.md) — case C: the frames of `r` in `M[n]` satisfy the condition of `VSmallRAll` (`T2VRASeedC`)
        - 🟡 [c1-last-dom](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom/README.md) — case C1: the frame of `q` in `M[n]` satisfies the condition of `VSmallRAll`, from the components of `qnS` in `X₁` and the levels of `r` in `M.take x` (`C1Lit`, `C1LevT`)
          - ✅ [c1-top-nokid](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom/c1-top-nokid/README.md) — case C1: a topped last counted child `c₀` of `r` in `M.take x` has no counted child (`C1TopNoKid`)
          - ✅ [c1-lit-untop](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom/c1-lit-untop/README.md) — case C1 with `c₀` not topped: the components of `qnS` at the levels of `r` in `M.take x` are components of `V` or of `X₁` (`C1LitU`)
          - 🟡 [c1-lev-t](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom/c1-lev-t/README.md) — case C1: the arguments of `r` in `M.take x` and in `M` are built by a chain of frames that goes on at every frame that rewrites in `M` (`C1ArgChZ`); reduced to the chain without its field about `v(b)` and the absorption of the drop
            - 🚨 [c1-arg-chain](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom/c1-lev-t/c1-arg-chain/README.md) — case C1: the chain of frames below `r` exists, from `c₀`, with only the field `B_M < arg_T(b)` of the frames that rewrite (`C1ArgChZ9`)
            - 🚨 [c1-drop-abs](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom/c1-lev-t/c1-drop-abs/README.md) — case C1: the absorption of the drop `M.take x` at the columns of `D` other than `q` (`C1AbsW`)
        - 🚨 [c2-last-frame](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c2-last-frame/README.md) — case C2: the frame of `q` in `M[n]` satisfies the condition of `VSmallRAll` (`T2VRASeedCLast2`)
      - 🟡 [vra-copy-esc](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-copy-esc/README.md) — a component of a copy frame that escapes the three bounds lies at a level of the source column (`T2VRACopyEsc2`)
        - 🟡 [esc-with-vra](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-copy-esc/esc-with-vra/README.md) — the levels of the copy columns, with `VSmallRAll` of `M[n − 1]` as a hypothesis (`T2VRACopyEsc4`)
          - 🚨 [copy-levels](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-copy-esc/esc-with-vra/copy-levels/README.md) — every level of a copy column is a level of the source column, the image of one above `V`, or `V′` (`T2VRACopyLev3`)
          - 🟡 [copy-level-vp](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-copy-esc/esc-with-vra/copy-level-vp/README.md) — at the level `V′` of a guarded copy column the frame satisfies the condition of `VSmallRAll` (`T2VRACopyVp`)
      - ✅ [v-dom](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/v-dom/README.md) — the hypothesis `hVD` is not needed: the components of `V′` that occur in `f(s)` are bounded by `VDomF`, the first field of `FDInW` (2026-11-19)
        - ✅ [shifted-tail](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/v-dom/shifted-tail/README.md) — the statement `NestedKeepLow` is not needed (2026-11-19; see v-dom)
      - 🟡 [kag-prefix](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/kag-prefix/README.md) — the components of `s − V` at the moving positions are dominated at each copy frame (`KG2`, from `KG3`); the first field of `KAG2P` is not needed (2026-11-19)
        - ✅ [root-edge](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/kag-prefix/root-edge/README.md) — the statement `RootEdgeWC` is not needed (2026-11-19; see kag-prefix)
        - ✅ [root-edge-n2](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/kag-prefix/root-edge-n2/README.md) — at every copy frame `v_P(r) = v_M(r)`, so the root edge at the frames with `v_P(r) ≠ v_M(r)` holds (`KAEdgeOff`)
        - 🚨 [moving-comps](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/kag-prefix/moving-comps/README.md) — the components at the moving positions of `s − a` are dominated (`KG3`)
- 🟡 [eval-order-preserving](eval-order-preserving/README.md) — `B < A` implies `eval(B) < eval(A)`
- 🟡 [eval-surjective](eval-surjective/README.md) — every standard-form term below the limit is `eval(B)` for a standard `B`
  - 🟡 [right-path](eval-surjective/right-path/README.md) — the rightmost path of `eval(A)` follows a path of columns that reaches the last column
  - 🟡 [fsd-lower-bound](eval-surjective/fsd-lower-bound/README.md) — `fsD(o_A(c), η) ≤ o_{A[n]}(c)` along the path to the last column
    - ✅ [lb-engine](eval-surjective/fsd-lower-bound/lb-engine/README.md) — the term lemmas for one frame, and the engine that carries the bounds along the chain
    - 🟡 [lb-t1](eval-surjective/fsd-lower-bound/lb-t1/README.md) — the lower bound for `t = 1` (`HEngPath`)
    - 🟡 [lb-t0](eval-surjective/fsd-lower-bound/lb-t0/README.md) — the lower bound for `t = 0` (`HCntAtG0`, `HCntStep0`)
    - 🟡 [lb-t2](eval-surjective/fsd-lower-bound/lb-t2/README.md) — the lower bound for `t = 2` at the last root (`HCntRoot2`)
      - ✅ [engine-on-call-set](eval-surjective/fsd-lower-bound/lb-t2/engine-on-call-set/README.md) — the engine for an arbitrary set of calls, not tied to `DepX` and `glueQ`
      - 🟡 [lb-t2-cnt](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-cnt/README.md) — `HCntRoot2` when `x` is a counted child of `q = P_0(x)`
      - 🟡 [lb-t2-bump](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/README.md) — `HCntRoot2` when `x` is the bump child of `q = P_0(x)`
        - 🟡 [bump-qn](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/bump-qn/README.md) — `HCntRoot2` on class bump when `q` is the last counted child of `r` (`HCntRoot2BumpQn`)
        - 🟡 [bump-c](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/bump-c/README.md) — `HCntRoot2` on class bump when `q` is not the last counted child of `r` (`HCntRoot2BumpC`)
          - 🚨 [c1-rules](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/bump-c/c1-rules/README.md) — case C1: the two frame rules of the flow, with the relation for every `k` (`C1RuleCA`, `C1RuleBA`)
          - 🚨 [c2-base](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/bump-c/c2-base/README.md) — case C2: the relation at the base `(o, r)` (`BumpBase SubC2`)
      - 🟡 [lb-t2-upg](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-upg/README.md) — `HCntRoot2` when `x − 1` upgrades to `x`
        - 🟡 [fsd-below-shift](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-upg/fsd-below-shift/README.md) — `fsD(X, k) ≤ σ^k(X₁)` for the argument `X` of `o_A(r)` (`UpgARes`)

## Points

- State on 2026-12-11, 20:00. Since 19:30 no new top theorem: `SubCopy` lost the field `topped` (it follows, `SubCopy.topped_eq`); the new file `V3SibSeq.lean` proves that equal bump subtrees give `SubCopy` from the fields `upg` and `isUpg` alone (`subCopy_of_block`; full build green, 1,685 jobs); and the measurements of [c2-chain-path](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/c2-q-frame/c2-chain-path/README.md) show that the copies hold only in the C2 frame and give a candidate route (sibling subtrees do not increase; under the premise the last two counted children have equal subtrees at `r` and at `c₀`). State at 19:30: the top theorems are `translation_order_res93` and `translation_surj_res103` (`V3SubCopy.lean`): as `res89`, `res99` below, with the C2 leaf `C2ChainPathR19`, whose path carries `r` and `c₀` and asks the field `hiPar` (`a = c₀`, `P_1(b) = P_1(d) = r`, `CL(d) ≠ []`) in place of `hiSame`, and the shape `RootHiCopy` (`col(d) = col(c₀)`, row 2 nonzero, the bump subtrees of `d` and `c₀` copied) in place of `RootHiSame`. Full build green (1,684 jobs). Before that: `translation_order_res92` and `translation_surj_res102` (`V3C2RootBW.lean`, `RootHiBW`: `bumpW(d) = bumpW(c₀)`); before that: `translation_order_res91` and `translation_surj_res101` (`V3C2HiPar.lean`, with `RootHiSame`); before that: `translation_order_res90` and `translation_surj_res100` (`V3C2HiShape.lean`, the field `hiShape`: `col(d) = col(b)`, `upg(b) = a`, `CL(d) ≠ []`); before that: `translation_order_res89` and `translation_surj_res99` (`V3C1ArgZ9.lean`): the C1 leaves are `C1ArgChZ9`, the chain from `c₀` after a first frame that rewrites with only the field `B_M < arg_T(b)` (the level field is proved, `lev_field_Z9`), and `C1AbsW`. Full build green (1,680 jobs). Before that: `translation_order_res88`, `translation_surj_res98` (`V3C1ArgZ8.lean`, the level field only where `b` upgrades to `b + 1` with `v(b + 1)` in `D`), `translation_order_res87`, `translation_surj_res97` (`V3C1ArgZ7.lean`, the level field only where `b` upgrades with row 2 equal to `0`), `translation_order_res86`, `translation_surj_res96` (`V3C1ArgZ6.lean`, the level field only at row 2 equal to `0`), and `translation_order_res85` and `translation_surj_res95` (`V3C1ArgZ5.lean`): the C1 leaves were `C1ArgChZ5`, the chain `ArgChZ4` from `c₀` after a first frame that rewrites (the level field holds at the first frame: every child of `r` has `P_1 = r`, `c1_par1_child`; the level field also allows `v_T(b) = v_M(b)`), and `C1AbsW`. Full build green (1,676 jobs). Before that: `translation_order_res84` and `translation_surj_res94` (`V3C1ArgZ4.lean`): the C1 leaves were `C1ArgChZ4`, the chain of `C1ArgChZ` without its field about `v(b)` and with the level field narrowed to `P_1(b)` (`c = P_1(b)`, or row 2 of `b` is `0` and `P_1(b) = r`; the values follow from `c1_upg_target`, `c1_child_col`, `HSibColV3` and `v` not decreasing along the chain), and `C1AbsW`. Full build green (1,675 jobs). Before that: `translation_order_res83` and `translation_surj_res93` (`V3C1Strong.lean`): the C1 leaves were `C1ArgChZ2`, the chain of `C1ArgChZ` without its field about `v(b)`, and `C1AbsW`, the absorption of the drop `M.take x` at the columns of `D = DepS M {v(q)}` other than `q` (see [c1-lev-t](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom/c1-lev-t/README.md)). The field about `v(b)` follows from `c1_drop_strong`: the drop of a C1 matrix is strong (`v_T(i) ⊴ v_M(i)`, `o_T(i) ⊴ o_M(i)` at every column `i < x`), by `deps_lhd_gen` on the closure of `v(q)`. Full build green (1,674 jobs). Before that: the top theorems `translation_order_res82` and `translation_surj_res92` (`V3C1ArgZ.lean`): the C1 leaf was `C1ArgChZ`, a chain of frames below `r` that goes on at every frame that rewrites in `M` (see [c1-lev-t](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom/c1-lev-t/README.md)); on the way `translation_order_res81`, `translation_surj_res91` (`V3C1ArgY3.lean`, the leaf `C1ArgChY3`) and `translation_order_res73`–`res79`, `translation_surj_res83`–`res89` (`V3C1LevX.lean`, `V3C1X1Lhd.lean`, `V3C1ArgCh.lean`, `V3C1ArgW.lean`, `V3C1ArgM.lean`, `V3C1ArgY.lean`). `translation_order_res80`, `translation_surj_res90` (`V3C1ArgY2.lean`) take the false `C1ArgChY2` and are not used. Full build green (1,673 jobs). Before that: the top theorems `translation_order_res72` and `translation_surj_res82` (`V3C2Tgt.lean`): `res71`, `res81` with `C2ChainPathR15` in place of `C2ChainPathR14` (the field `tgt` is proved: `hC2PathR14_of_R15`). Full build green (1,664 jobs). Before that: `translation_order_res71` and `translation_surj_res81` (`V3C1LevA.lean`): `res69`, `res79` with `C1AncRwY` in place of `C1LevTM` (`c1LevTM_of_ancY`: the frame of `M.take x` at a row-0 ancestor of `r` is `anc_frame_take`, and the subscripts agree by `c1AncRwV_of_Y`). Full build green (1,663 jobs). Before that (the same day): `translation_order_res70` and `translation_surj_res80`, with `C1AncRwV` (a rewrite in `M` is a rewrite in `M.take x` at those frames). Before that: `translation_order_res69` and `translation_surj_res79` (`V3C1LevM.lean`): `res68`, `res78` with `C1LevTM` in place of `C1LevT` (`c1LevT_of_M`). Full build green (1,662 jobs). Before that: `translation_order_res68` and `translation_surj_res78` (`V3C1Jump.lean`): `res43`, `res53` with `C1LitU` proved (`c1LitU_jump`, `hLU_holds`) and the C2 inputs from `C2ChainPathR14` with `BumpOnly` proved (`hBO_holds`). Full build green (1,661 jobs). `res47`–`res67` and `res57`–`res77` take `C1UntopPath` (`hP`) or `C1UntopLinks` (`hPL`), which are false (`V3C1LinksCex.lean`), and are not used. Before that: `translation_order_res66` and `translation_surj_res76` (`V3C2BumpOnlyStd.lean`): `res65`, `res75` with `BumpOnly` proved. Before that: `translation_order_res65` and `translation_surj_res75` (`V3C2Take.lean`): `res64`, `res74` with `C2ChainPathR14` and the new hypothesis `hBO` (`BumpOnly`, leaf `bump-only`; `hC2PathR13_of_R14`). Before that: `translation_order_res64` and `translation_surj_res74` (`V3C2Take.lean`): `res63`, `res73` with `C2ChainPathR13` (`hC2PathR12_of_R13`: in the topped case only `SibSingleW`; `block_kid_single`). Before that: `translation_order_res63` and `translation_surj_res73`: `res62`, `res72` with `C2ChainPathR12` (`hC2PathR11_of_R12`: in the topped case only `SibSingle`). Before that: `translation_order_res62` and `translation_surj_res72` (`V3C2AccHi.lean`): `res47`, `res57` with `C2ChainPathR11` (`hCutB_of_R11`: `AccLePHi` from the shape facts `hiSame`, `RootHiSame`). Before that: `translation_order_res61` and `translation_surj_res71` (`V3C2Sib.lean`): `res47`, `res57` with `C2ChainPathR10` in place of `hVF21` and `hC2R4` (`hCutB_of_R10`, `hVF21_of_R10`). Full build green (1657 jobs, with `V3C2Take.lean`). `res48`–`res70` take `C2ChainShape` or one of its restatements, which are false (the sibling chain), and are not used. Before that: `translation_order_res60` and `translation_surj_res70` (`V3C2BumpOne.lean`): `res59`, `res69` with the path shape `C2ChainPathR9` (counted links only, or `BumpOne`) in place of `C2ChainPathR8` (`hC2PathR8_of_R9`: the bump value fields at the one bump link are proved). Before that: `translation_order_res59` and `translation_surj_res69` (`V3C2AccLe.lean`): `res58`, `res68` (`V3C2RightEnd.lean`, `RightEnd` from the end cut and `tgt`) with `AccLePHi` in place of `AccLeP` (`hC2PathR7_of_R8`). Before that: `translation_order_res57` and `translation_surj_res67` (`V3C2StepCore.lean`). The chain from `res53`: `res54`, `res64` (`V3C2Earlier.lean`, `earlier` at counted links proved), `res55`, `res65` (`V3C2BumpList.lean`, the list structure of the bump fields proved), `res56`, `res66` (`V3C2StepSide.lean`, the easy step cases proved, residual `StepCore`), `res57`, `res67` (`V3C2StepCore.lean`, `StepCore` from `RightEnd` and `AccLeP`). Before that: `translation_order_res53` and `translation_surj_res63` (`V3C2Level.lean`): `res52`, `res62` with `C2ChainPathR2` in place of `C2ChainPathR` (`hC2PathR_of_R2`: the level `s′ ≤ v_M(a)` at counted links is proved). Before that: `translation_order_res52` and `translation_surj_res62` (`V3C2PathSide.lean`): `res47`, `res57` with `C2ChainPathR` (the side conditions on the links of the path derivation) in place of `hVF21` and `hC2R4` (`hCutB_of_pathR`). `res48`–`res51` (`V3C2ChainAsm.lean`, `V3TopNoVF.lean`, `V3C2RootSide.lean`, `V3C2CountSide.lean`) take the false `C2ChainSides` or its narrowings and are not used. Before that: `translation_order_res49` and `translation_surj_res59` (`V3TopNoVF.lean`): `res48`, `res58` without `hVF21` (`hVF21_of_chain`). Before that: `translation_order_res48` and `translation_surj_res58` (`V3C2ChainAsm.lean`): `res47`, `res57` with `C2ChainShape` and `C2ChainSides` in place of `hC2R4` (`hCutB_of_chain`). Before that: `translation_order_res47` and `translation_surj_res57` (`V3InvK.lean`): `res46`, `res56` with `C1UntopPath` in place of `C1UntopPath2` (`c1UntopPath2_of`, from `rowK_std`, `rowJ_std`). Before that: `translation_order_res46` and `translation_surj_res56` (`V3C1KeepBot2.lean`): `res45`, `res55` (`V3C1KeepBot.lean`) with `C1UntopPath2` in place of `C1UntopPath` and `C1KeepBot` (`c1KeepBot_of`). Before that: `translation_order_res44` and `translation_surj_res54` (`V3C1Keep.lean`): `res43`, `res53` with `C1UntopPath` and `C1Keep` in place of `C1LitU` (`c1LitU_of_keep`). Before that: `translation_order_res43` and `translation_surj_res53` (`V3TopC1LU.lean`): `res40`, `res50` with `C1TopNoKid` proved (`c1TopNoKid_holds`). `translation_order_res41`, `translation_surj_res51` and `res42`, `res52` (`V3TopC1U.lean`, `V3C1NoKid.lean`) take the false `C1UntopShape` and are not used. Before that: `translation_order_res40` and `translation_surj_res50` (`V3TopFDLow.lean`): `res39`, `res49` with `T2CopyK FDInWLow` in place of `T2CopyK FDInW` (`hInW_of_low`). Before that: `translation_order_res39` and `translation_surj_res49` (`V3TopC1.lean`): `res38`, `res48` with `hSC` replaced by `C1TopNoKid`, `C1LitU`, `C1LevT`, `T2VRASeedCLast2` (`hSC_res_c1`). Before that: `translation_order_res38` and `translation_surj_res48` (`V3TopKA.lean`): `res37`, `res47` with `T2VRAK KG3` in place of `T2VRAK KAG2P` (the copy transport `qVRAshK_KVW` reads `FDInW` and `KG2` only). Before that: `translation_order_res37` and `translation_surj_res47` (`V3TopVF.lean`): `res36`, `res46` without `hVD` (the copy transport `qVRAshK_KVF` reads `VDomF` from `FDInW`). Before that: `translation_order_res36` and `translation_surj_res46` (`V3TopFDW.lean`): `res35`, `res45` with `hFD` replaced by `T2CopyK FDInW` (`hFD_resW`). Before that: `translation_order_res35` and `translation_surj_res45` (`V3TopNested.lean`; `res33`, `res43` of `V3TopQR.lean` with `hVD` narrowed to `VDomTailN` (`res34`, `res44`) and then to `VDomNested`),
  in the namespace `Ytosk.V3Main.SeedPF`. They are `translation_order_res30` (`V3KAG2Prefix.lean`) and
  `translation_surj_res40` (`V3LbT2Asm.lean`; it replaced `translation_surj_res39` of `V3LBT0B.lean`) without the
  hypothesis `T2VRAQNDom` (`res31`, `res41`, `V3TopQNN.lean`) and with the seed bundle `SeedVFResV3R22` (no field
  `qnDomF`, `res32`, `res42`, `V3TopQNF.lean`) in place of `SeedVFResV3R21`, then `SeedVFResV3R22Q` (no field
  `pf.qr`) and without the hypothesis `hK6` (`C2Kids6`, a theorem). The full build is green (1616 jobs), there is no `sorry`, and the axioms are `propext`,
  `Classical.choice`, `Quot.sound`. `Inv3V3` is the repaired invariant (`## Plan`, step 1).
- **No hypothesis of the top theorems is known to be false** (since 2026-11-17; the hypothesis `hP` of `res47`–`res67`, added on 2026-11-20, was found false on 2026-12-11, and `res68`–`res74`, `res78`–`res84` do not take it; the C1 leaf `C1LevT` of `res39`–`res68` (in the form taken until 2026-12-11), its forms `C1LevTM` (`res69`, `res79`) and `C1AncRwV`, `C1AncRwY` (`res70`–`res72`, `res80`–`res82`) were found false on 2026-12-11 (a standard matrix of 15 columns, [c1-lev-t](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom/c1-lev-t/README.md)); `C1LevT` and `C1LevTM` were restated with the alternative `C1DomAt`, so `res39`–`res69` now take the restated forms, and `res73`–`res79`, `res83`–`res89` do not take `C1AncRwY`; `C1ArgChY2` of `translation_order_res80`, `translation_surj_res90` was found false the same day, and `translation_order_res81`, `translation_surj_res91`, `translation_order_res82`, `translation_surj_res92` do not take it, nor do `translation_order_res83`, `translation_surj_res93`, `translation_order_res84`, `translation_surj_res94`, `translation_order_res85`, `translation_surj_res95`, `translation_order_res86`, `translation_surj_res96`, `translation_order_res87`, `translation_surj_res97`, `translation_order_res88`, `translation_surj_res98`, `translation_order_res89`, `translation_surj_res99`). The three that were false at grafted
  standard matrices are gone: `T2VRAQNDom` and the field `qnDomF` are proved in the repaired forms, and `hVD` is
  restated as `VDomN`. The former proof of inconsistency `res30_hyps_false` was about the former `Inv3V3` and was
  removed with the repair. Plan step 3 measures the rest on the grafted family.
- The hypotheses of the two theorems are the 16 "order residuals" (under `std-has-inv`; `SeedVFResV3R21` is
  split into three directories) and `HCntRoot2` (`eval-surjective/fsd-lower-bound/lb-t2`). The workflow of
  2026-11-15 reduced most of them in Lean to the narrower leaves of the present tree (153 new files
  `Ytosk/lean/Ytosk/V3A<Tag>*.lean`, namespaces `Ytosk.A<Tag>`). Several agents checked in drafts that their
  theorems fit the top theorems in place of the old hypotheses. New top theorems built from these reductions are
  not assembled yet.
- Both halves depend on `std-has-inv`. Order preservation needs nothing else. Surjectivity needs, in addition,
  only `lb-t2`.
- Where to work, and in which order: see `## Plan` above.
- Working rules. Each comes from an error that was actually made.
  - Measure a statement on the sets before proving it in Lean. Count the size of an exhaustive check before
    running it.
  - Test a statement about terms by brute force before Lean, including term sizes 8–9. Absorption in sums starts
    there; three statements that held up to size 6 were false.
  - A statement that holds on the basic sets can fail on extended shapes (one more column, grafted shapes,
    expansions of special families). Measure a residual on all sets.
  - Before carrying a residual through the induction, read the places that use it. A weaker form may suffice.
  - A definition quantified over every decomposition of a term tends to be unsatisfiable. Measure the degenerate
    decompositions.
  - Do not write an unverified statement as a fact. Say how it was verified: measured on which sets, or proved
    in which Lean theorem.
- Commands (`<repo>` is the absolute path of the repository root).
  - Check one file: `LEANMAN_TIMEOUT=900 leanman check --backend lean -C <repo>/Ytosk/lean <repo>/Ytosk/lean/Ytosk/<File>.lean`.
    A relative file path fails.
  - Full build: `env --chdir=<repo>/Ytosk/lean nice -n 5 leanman build`. A new file has to be built before a file
    that imports it can be checked.
  - Do not run `lake` or `lean` directly.
  - A new Lean file: append its root at the end of the roots in `Ytosk/lean/lakefile.toml`. Do not touch the
    other roots.
  - Measurements: `nice -n 15`, at most 6 processes at a time.

## Notation

- `M`: a standard matrix (`Std M`: reached from SRO by expansions). `x`: its last column. `t`: the lowest row of
  `x` with a nonzero entry (0, 1 or 2; the type of the step). `r = P_t(x)`: the bad root. `L = x − r`.
  `q = P_0(x)`. `P_j(i)`: the parent of column `i` in row `j`.
- `M[n]`: the expansion (Lean `expand M n`, where `n` is the number of copies of the bad part). `M[0]` and `M[1]`
  are prefixes of `M`. For `n ≥ 2` copies of the bad part are appended. `N = M[n]`.
- `o(i)`, `v(i)`: Ytosk's values of column `i`. `ρ`: the valuation of `M` (`ρ.o i`, `ρ.v i`; `Cons M ρ` says that
  `ρ` satisfies the defining equations). `σ`: the valuation of `N`. `o_M`, `o_N`: the values in `M` and in `N`.
  `eval(M)`: the sum of `o` over the roots (`root M ρ`; `Val M t`).
- `v(i)`: it is 0 if row 1 of `i` is 0. Otherwise `v(i) = v(P_1(i)) + W`, where `W = 1`; or `W` is the last
  summand of `v(k)` if `i` upgrades to `k` (`upg M i = some k`); or `W = ω^(1 + bump terms)` if row 2 of `i` is 1.
- `o(i) = ψ_{v(i)}(X)` with `X = spArg(v(i), 0, S)`, where `S` is the sum of `o(c)` over the counted children `c`
  of `i` (`CL M i`). A child is counted unless it is the bump child, or it is the target of an upgrade and topped.
- `spArg(v, pre, S)` processes the summands of `S` from left to right, one frame per summand:
  `step(v, pre, ψ_s(y))` is `H s y` if `pre < y` and `Ω_v < ψ_s(y)` (the trigger), and `pre + ψ_s(y)` otherwise.
  `Ω_v` stands for `ψ_v(0)`.
- `bump M i = (e0(i) + 1, e1(i), 1)`, where `e0`, `e1` are the entries of rows 0 and 1. The bump child of `i` is
  a child with this column. It contributes its bump term `ω^(the sum of o over its children)` to `v(i)`.
- A call is `(o, i)` or `(v, i)`: one evaluation of `o` or `v` at a column.
- `b ◁ a` (`Lhd z b a`): Buchholz's relation (1986, before Lemma 3.4). It implies `b < a`.
  `fsD a η`: the fundamental sequence of `a` at the index `η`.
- `comps u a`: the components of `a` at the level `u`.

## How to use this directory

- `agents/` is the working directory for agents. Everything outside `agents/` is information for humans. Agents
  keep their working knowledge here: the structure of the work, the points of each lemma, measured facts, failed
  routes. They do not put working notes into the human-facing documents.
- One directory is one lemma. The children of a directory are the lemmas into which its lemma is split (the
  parent follows from the children). A directory name is a short claim in kebab-case (`std-has-inv`,
  `drop-keeps-inv`). The Lean name of the statement is written in the README, so narrowing or renaming the Lean
  statement does not rename the directory.
- All Markdown under `agents/`, in every recursive subdirectory, follows `my-github-md-rule` in mode 4 (English
  main, both languages): `README.md` is English and is the main file, `README-ja.md` is Japanese, and both have
  the same content. Every Markdown file starts with the line
  `[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)`. A document other than a README is
  `<name>.md` with its translation `<name>-ja.md`, and its language links use these names. A link from a
  Japanese file to another directory points to that directory's `README-ja.md`.
- A README has, in this order: the navigation line; the directory name; the claim in one line; `Status:`;
  `## Lemma` (the statement, then the Lean names and files); `## Tree` (the direct children with their marks);
  `## Points` (what to know when working at this level: method, measured facts, false forms that were found,
  failed routes, material). This root README also has the goal, the plan, the whole tree, the notation and these rules.
- When a lemma is split: create one child directory per sub-lemma with both READMEs, list the children in the
  parent's `## Tree`, and add them to the whole tree in this file.
- When a status changes: update `Status:` in the lemma's README, the mark in the parent's `## Tree`, and the mark
  in the whole tree in this file, in both languages. Then run `python3 agents/check_tree.py`, which checks that
  these places agree.
- When you work on an open lemma: keep its row in the table of `## Plan` true, in both languages. The row
  has the mark of how far the lemma was tried (🧭, ❔, ⛔) and what is known. A lemma that was tried without
  success gets ⛔, and the failed routes go into the `## Points` of its README. When an open leaf is split,
  closed or added, add or remove its rows. The order of the plan may be changed, as `## Plan` says.
  `check_tree.py` checks that the table lists exactly the open leaves of the tree.
- Working files of a lemma (probes, logs, notes) go into the directory of that lemma. Lean sources stay in
  `Ytosk/lean/Ytosk/`. Material made before this directory existed stays in `tmp/claude/` and `tools/`, and the
  READMEs refer to it by its path from the repository root.
- Keep the points short and factual. A point that turns out to be wrong is removed, not left with a correction
  note.
