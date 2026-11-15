[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-t0

the lower bound for `t = 0` (`HCntAtG0`, `HCntStep0`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

`t = 0`, `n = k + 2`, `N = A[n] = A.take(r) ++ B^n`: for every row-0 ancestor `c < r` of `r`, `fsD(o_A(c), k) ≤ o_N(c)`.

`HCntAtG0` is the case `c = g = P_0(r)`; `HCntStep0` uses the same conclusion.

Lean: `V3LBT0.lean` (`counted_root0`, `t0_y0_zero`, `t0_og_lb`), `V3LBT0Main.lean` (`t0_engine`, `t0_path`, `hCntAtG0_of`, `hCntStep0_of`, `translation_surj_res38`), `V3LBT0B.lean` (`t0_base_B`, `t0_base_P`, `hT0BaseB_of`, `hT0BaseP_of`, `translation_surj_res39`)

## Tree

No children. This lemma is a leaf.

Depends on (not a child): [std-has-inv](../../../std-has-inv/README.md)

## Points

- No work is left in this directory. The open hypotheses are leaves of `std-has-inv` (`HDropV3`, `HFrameV3`, `T0SeedsN`, `Inv3V3` of every standard matrix).
- The frames change only around `g = P_0(r)`. Base calls: `(o, g)` if `r` is a counted child of `g`; `(v, g)` if `r` is the bump child of `g`; `(v, p)` if `g` is the bump child of `p = P_0(g)`. The engine is `lb_engine_gen` with scope `X = r`.
- Measured base classes (`tmp/claude/t0base.py`; 4 sets, at most 6,000 matrices each, `n = 2, 3`): A1 (15,880) — all copy roots are counted children of `g`, the new argument has `n − 1` copies of `omid` and then `o1`; A2 (264) — the first copy root is not counted, `n − 2` copies, and then `Y0 = 0`; B (3,726) — `r` is the bump child of `g`; P (854) — `g` is the bump child of `p`.
- The pattern "which copy roots are counted children of `g`" has only two forms: all, or all but the first (`tmp/claude/t0base2.py`, `n = 2 … 4`).
- `o1`, the value of the last copy root, is not `omid` in general (it differs in 23% of A1 and 69% of B). `o1 ≤ omid` always holds.
- In this setting the glued valuation equals `σ` on every column, so the hypotheses `hEo`, `hEv` of the engine reduce to "the equation in `N` is the equation in `A`".
- The bases give strict lower bounds (needed for `k = 0`): the last copy contributes one strict step.
- Upper bounds at the bases: S1, S2, S3 of `T0SeedsN`.
