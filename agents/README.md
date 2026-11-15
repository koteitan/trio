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

## Tree

Marks:

- ✅ proved in Lean with no open hypothesis below it.
- 🟡 reduced: proved in Lean from other lemmas of this tree that are still open. These are its children, or the
  lemmas named under "Depends on" in its `## Tree`. A 🟡 lemma without ⬜ descendants has no work left in its
  own directory.
- ⬜ open: not proved. In Lean it is a hypothesis of the top theorems, or it is not stated yet.

The whole tree (every other README lists only its direct children):

- ✅ [eval-defined](eval-defined/README.md) — `eval(M)` is defined for every standard `M ≠ SRO`
- 🟡 [std-has-inv](std-has-inv/README.md) — every standard `M` (`≠ SRO`, `≠ []`) carries the value invariant `Inv3V3`, and `eval(M[n]) < eval(M)`
  - ✅ [base-has-inv](std-has-inv/base-has-inv/README.md) — `SRO[n]` has the invariant
  - ⬜ [frame-holds](std-has-inv/frame-holds/README.md) — the frame fields of the last column and the leaf conditions hold at every standard matrix (`HFrameV3`)
  - ⬜ [drop-keeps-inv](std-has-inv/drop-keeps-inv/README.md) — the inputs of the drop lemma hold at the last column of every standard matrix (`HDropInputsV3`)
  - 🟡 [expand-t0-keeps-inv](std-has-inv/expand-t0-keeps-inv/README.md) — the expansion of type `t = 0` keeps the invariant and lowers the value
    - ⬜ [t0-absorb](std-has-inv/expand-t0-keeps-inv/t0-absorb/README.md) — the absorption input of `t = 0` (`T0AbsWU`)
    - ⬜ [t0-seeds](std-has-inv/expand-t0-keeps-inv/t0-seeds/README.md) — the values around `g = P_0(r)` drop by `◁` in `M[n]` (`T0SeedsN`)
  - 🟡 [expand-t1-keeps-inv](std-has-inv/expand-t1-keeps-inv/README.md) — the expansion of type `t = 1` keeps the invariant and lowers the value
    - ⬜ [t1-qr-inputs](std-has-inv/expand-t1-keeps-inv/t1-qr-inputs/README.md) — the local inputs of `t = 1`, `q = r` (`HQRInputsStepV3`)
    - ⬜ [t1-qn-inputs](std-has-inv/expand-t1-keeps-inv/t1-qn-inputs/README.md) — the local inputs of `t = 1`, `q ≠ r` (`HQNInputsV3`)
  - 🟡 [expand-t2-keeps-inv](std-has-inv/expand-t2-keeps-inv/README.md) — the expansion of type `t = 2` keeps the invariant and lowers the value
    - ⬜ [t2-below](std-has-inv/expand-t2-keeps-inv/t2-below/README.md) — the seed columns of `M[n]` before `x` (`T2BelowAtV3U2`)
    - 🟡 [t2-seed-frames](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/README.md) — the frames of the seed column in every `M[n]` (`SeedVFResV3R21`)
      - ⬜ [qr-no-switch](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qr-no-switch/README.md) — case qr: the trigger at the last child before `x` does not switch off in the drop (`QRNoSwitchD`)
      - ⬜ [c2-root-frames](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/README.md) — case C2: the frames of `r` in every `M[n]` satisfy the seed properties (`SeedFr QPF`, `SeedFr QVF`)
      - ⬜ [qn-dom-f](std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qn-dom-f/README.md) — case qn: the components of `s′ = v_N(q)` are dominated (`T2SeedQNDomF`)
    - ⬜ [c2-kids](std-has-inv/expand-t2-keeps-inv/c2-kids/README.md) — case C2: the values of the counted children of `r` in `M[n]` (`C2Kids6`)
    - ⬜ [c2-root-rel](std-has-inv/expand-t2-keeps-inv/c2-root-rel/README.md) — case C2: the argument of `o(r)` built from all counted children does not grow (`T2C2RootRel4`)
    - ⬜ [sibling-v-le](std-has-inv/expand-t2-keeps-inv/sibling-v-le/README.md) — for adjacent same-column siblings `u < w`, `v(w) ≤ v(u)` (`HSibColV3`)
    - 🟡 [t2-copy-frames](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/README.md) — the frames of the copies in `M[n]` satisfy the component conditions
      - ⬜ [fd-shift](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/fd-shift/README.md) — `FrameDom` is preserved by the shift at each real copy frame (`FDshAt`)
      - ⬜ [vra-qn-dom](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-qn-dom/README.md) — case qn: the components of `s′ = v_N(q)` at the levels of `r` (`T2VRAQNDom`)
      - ⬜ [vra-seed-c](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/README.md) — case C: the frames of `r` in `M[n]` satisfy the condition of `VSmallRAll` (`T2VRASeedC`)
      - ⬜ [vra-copy-esc](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-copy-esc/README.md) — a component of a copy frame that escapes the three bounds lies at a level of the source column (`T2VRACopyEsc2`)
      - ⬜ [v-dom](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/v-dom/README.md) — the components of `V′` are dominated at each copy frame (`VDomU`)
      - ⬜ [kag-prefix](std-has-inv/expand-t2-keeps-inv/t2-copy-frames/kag-prefix/README.md) — the components of `a` and of `s − V` are dominated at each copy frame (`KAG2P`)
- 🟡 [eval-order-preserving](eval-order-preserving/README.md) — `B < A` implies `eval(B) < eval(A)`
- 🟡 [eval-surjective](eval-surjective/README.md) — every standard-form term below the limit is `eval(B)` for a standard `B`
  - 🟡 [right-path](eval-surjective/right-path/README.md) — the rightmost path of `eval(A)` follows a path of columns that reaches the last column
  - 🟡 [fsd-lower-bound](eval-surjective/fsd-lower-bound/README.md) — `fsD(o_A(c), η) ≤ o_{A[n]}(c)` along the path to the last column
    - ✅ [lb-engine](eval-surjective/fsd-lower-bound/lb-engine/README.md) — the term lemmas for one frame, and the engine that carries the bounds along the chain
    - 🟡 [lb-t1](eval-surjective/fsd-lower-bound/lb-t1/README.md) — the lower bound for `t = 1` (`HEngPath`)
    - 🟡 [lb-t0](eval-surjective/fsd-lower-bound/lb-t0/README.md) — the lower bound for `t = 0` (`HCntAtG0`, `HCntStep0`)
    - ⬜ [lb-t2](eval-surjective/fsd-lower-bound/lb-t2/README.md) — the lower bound for `t = 2` at the last root (`HCntRoot2`)
      - ⬜ [engine-on-call-set](eval-surjective/fsd-lower-bound/lb-t2/engine-on-call-set/README.md) — the engine for an arbitrary set of calls, not tied to `DepX` and `glueQ`
      - ⬜ [lb-t2-cnt](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-cnt/README.md) — `HCntRoot2` when `x` is a counted child of `q = P_0(x)`
      - ⬜ [lb-t2-bump](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/README.md) — `HCntRoot2` when `x` is the bump child of `q = P_0(x)`
      - ⬜ [lb-t2-upg](eval-surjective/fsd-lower-bound/lb-t2/lb-t2-upg/README.md) — `HCntRoot2` when `x − 1` upgrades to `x`

## Points

- State on 2026-11-15. The top theorems are `translation_order_res30` (`V3KAG2Prefix.lean`) and
  `translation_surj_res39` (`V3LBT0B.lean`), in the namespace `Ytosk.V3Main.SeedPF`. The full build is green
  (1455 jobs), there is no `sorry`, and the axioms are `propext`, `Classical.choice`, `Quot.sound`.
- The open lemmas of this tree are exactly the hypotheses of these two theorems: 17 "order residuals" (the ⬜
  leaves under `std-has-inv`; one of them, `SeedVFResV3R21`, is split into three directories) and `HCntRoot2`
  (`eval-surjective/fsd-lower-bound/lb-t2`).
- Both halves depend on `std-has-inv`. Order preservation needs nothing else. Surjectivity needs, in addition,
  only `lb-t2`.
- Where to work:
  1. `lb-t2`, the last leaf of the surjectivity side. The method (the lower-bound engine) worked for `t = 0` and
     `t = 1`. For `t = 2` the measurements are done and Lean is not started.
  2. The core of the order side: three leaves with two unsolved types. "The change of the value of the last leaf
     does not switch a trigger" (`qr-no-switch`, and the second field of `c2-kids`), and "monotonicity at the
     last leaf" (`sibling-v-le`). Six routes were tried and each came back to the same core. Read the failed
     routes in those READMEs before starting.
  3. The other order residuals are measured, and have not been examined in their present form. Several are
     bundles whose fields have to be listed first.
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
  failed routes, material). This root README also has the goal, the whole tree, the notation and these rules.
- When a lemma is split: create one child directory per sub-lemma with both READMEs, list the children in the
  parent's `## Tree`, and add them to the whole tree in this file.
- When a status changes: update `Status:` in the lemma's README, the mark in the parent's `## Tree`, and the mark
  in the whole tree in this file, in both languages. Then run `python3 agents/check_tree.py`, which checks that
  these places agree.
- Working files of a lemma (probes, logs, notes) go into the directory of that lemma. Lean sources stay in
  `Ytosk/lean/Ytosk/`. Material made before this directory existed stays in `tmp/claude/` and `tools/`, and the
  READMEs refer to it by its path from the repository root.
- Keep the points short and factual. A point that turns out to be wrong is removed, not left with a correction
  note.
