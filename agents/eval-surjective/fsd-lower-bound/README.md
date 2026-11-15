[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# fsd-lower-bound

`fsD(o_A(c), η) ≤ o_{A[n]}(c)` along the path to the last column

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

For a standard `A` with last column `x ≠ (0,0,0)` of type `t`, and the columns `c` on the path from the root to `x`:

`fsD(o_A(c), η) ≤ o_{A[n]}(c)`,

where `η = o_{A[n]}(x)` for `t = 1`, and `η = k` with `n = k + 2` for `t = 0` and `t = 2`. The value in the expansion is at least the fundamental sequence of the old value.

Lean: `HEngPath`, `HCntAtG0`, `HCntStep0`, `HCntRoot2` (`WfCofC3.lean` and the files it imports)

## Tree

- ✅ [lb-engine](lb-engine/README.md) — the term lemmas for one frame, and the engine that carries the bounds along the chain
- 🟡 [lb-t1](lb-t1/README.md) — the lower bound for `t = 1` (`HEngPath`)
- 🟡 [lb-t0](lb-t0/README.md) — the lower bound for `t = 0` (`HCntAtG0`, `HCntStep0`)
- 🚨 [lb-t2](lb-t2/README.md) — the lower bound for `t = 2` at the last root (`HCntRoot2`)

## Points

- Carry the pair of bounds `fsD(old, η) ≤ new ≤ old` along the chain of calls that depend on the change. The lower bound alone cannot be carried: without the upper bound the frame lemma is false at a frame with a trigger (`tmp/claude/lb/test_L1n.py`).
- Measured structure (`tmp/claude/lbwalk.py`, `depbranch.py`): the calls that depend on `x` form one chain — every such call has exactly one dependency inside the set — and both bounds hold at every call of the chain.
- The upper bound at the first frame that changes cannot be derived from terms alone (the trigger holds only on the new side). It is taken from the order residuals: `HQRInputsStepV3` for `t = 1`, `T0SeedsN` for `t = 0`.
- `η = 0` (`k = 0`): the frame lemmas are false with a non-strict lower bound. The carried relation is "`η ≠ 0`, or the lower bound is strict" (`tmp/claude/lb/test_L1z.py`, `test_L2z.py`).
- A frame whose shape changes in `A[n]` is a "base": it is computed explicitly. Above the bases the engine carries the relation through unchanged frames.
- Test a term lemma by brute force before Lean (`tmp/claude/lb/`). All frame lemmas here were tested first.
