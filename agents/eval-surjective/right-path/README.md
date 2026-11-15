[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# right-path

the rightmost path of `eval(A)` follows a path of columns that reaches the last column

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

A group of proved leaves of `EvalFSNZ 2`:

- `RPType`: the rightmost path of the value `eval(A)` ends at a successor argument if and only if the type of the last column is not 1,
- `HDiagLoc`, `HDiagStep`: the location of the diagonal point for `t = 1` and its propagation to the parent along the path (via `HDiagStepBumpTop`, `HDiagBumpArgNe`),
- `HGood3`, `HRootSP`: obtained from `Inv3V3` of every standard matrix.

Lean: `ColStep` (`V3RPReach.lean`), `colPath_value` (`V3RPProof.lean`), `colReach_of_endAt`, `topped_upgrade_pred` (`V3RPReachProof.lean`), `V3RPType.lean`, `V3DiagStepBumpTop.lean`, `V3DiagLoc.lean`, `V3DiagBumpArg.lean`, `V3DiagBumpArgProof.lean`, `V3InvRes.lean`

## Tree

No children. This lemma is a leaf.

Depends on (not a child): [std-has-inv](../../std-has-inv/README.md)

## Points

- No work is left in this directory. The proofs of `HGood3` and `HRootSP` use `Inv3V3` of every standard matrix, so the open hypotheses are the leaves of `std-has-inv`.
- Path of columns: `o(i)` goes to `o` of the last counted child of `i`, or to `v(i)` if there is none. `v(i)` stops if row 1 of `i` is 0; stops if row 2 is 0 and `i` does not upgrade (`v = V + 1`); goes to `v(k)` if `i` upgrades to `k`; goes to `o` of the last child of the last bump child if row 2 is 1.
- Starting from `o` of the last root, the path reaches `x` in all measured cases (about 115,000). It stops with `v(x) = 0` for `t = 0`, `v(x) = V + 1` for `t = 1`, and `ω^1` or `ω^0` for `t = 2`.
- For `t = 1` the path always reaches `o(x) = Ω_{V+1}` and does not pass a successor argument; for `t = 0` and `t = 2` it always stops at a successor argument.
- The structural reachability is proved by induction on the size of the subtree. Key fact: an upgraded topped column is upgraded from the column just before it (`topped_upgrade_pred`).
- False statements found: `v(r) < v(d)` for a bump ancestor `d` of `r` (5,365 exceptions); "the argument of `o(r)` is a subterm of the argument of the ancestor" (22,139 exceptions); the upward propagation of cofinality `ω` in general (`frame_argument_cof_counterexample`).
- Probes: `tmp/claude/rightpath.py`, `rightpath_step.py`, `colwalk.py`, `diagloc.py`, `diagstep_bump.py`.
