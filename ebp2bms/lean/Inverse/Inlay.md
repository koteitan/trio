[← Back](../README.md) | [Chinese (Simplified)](Inlay-zh-Hans.md) | [Chinese (Traditional)](Inlay-zh-Hant.md) | [English](Inlay.md) | [Japanese](Inlay-ja.md) | [Korean](Inlay-ko.md)

# Rank preservation through 000 111 210 210 110 221 320 300 411 510 510 210 310 400

[Previous interval](Arbor.md) | [Theorem for the entire interval](InlayCut.lean) | [Partition of the remaining intervals](OmegaPartition.md)

Three digits denote each column and spaces denote concatenation. Each row below pairs all standard matrices up to the matrix on the left with all countable standard terms up to the term on the right.

    w = omega
    W_i = psi_i(0)
    U(x) = psi_w(x)
    A = U(W_w + W_1)
    C = psi_0(A)
    B = U(W_w + C)
    P = 000 111 210 210
    Q = P 110 221 320 300 411 510 510

| Matrix endpoint | Term endpoint |
|---|---|
| P | C |
| P 110 221 320 (previous) | psi_0(A + psi_1(U(W_2))) |
| Q | psi_0(A + psi_1(B)) |
| Q 210 | psi_0(A + psi_1(B + W_1)) |
| Q 210 310 | psi_0(A + psi_1(B + psi_1(W_1))) |
| Q 210 310 400 (current) | psi_0(A + psi_1(B + psi_1(psi_1(1)))) |

## Expansion of the upper endpoint

Denote the matrix in the final row by R and the term by t. Theorems [expand_roof and eval_expand](InlayCut.lean) prove the next two formulas for every natural number n.

    R[n] = Q 210 (n copies of 310)
    evaluate(R[n]) = t[n] = psi_0(A + psi_1(B + psi_1(W_1 * n)))

For example, R[0] is Q 210, R[1] is Q 210 310 and R[2] is Q 210 310 310.
This index-by-index agreement is proved for the endpoint R. For the whole interval we use the cofinality property below.

## Properties of the conversion

Import `Inverse.InlayCut` and use the theorems in `Ytosk.Inverse.Inlay.Bound`.
No assumption of global descent or cofinality is needed.

| Theorem | Result |
|---|---|
| `rank_all`, `rank_val` | Each matrix rank equals the ordinal denoted by its value. The inverse preserves input rank even after embedding the output in `bmsAllL 2` from googology-lean |
| `run_iff`, `extends_segment` | Ytosk's `Val` characterizes the inverse in the interval. Outputs in the earlier interval remain unchanged |
| `search_iff`, `agrees` | Search from SRO succeeds with sufficiently many steps and keeps returning the same matrix |
| `locate_iff_rank` | If the input term or candidate matrix lies in the interval, prefix search returns the candidate exactly when ranks agree |
| `onto`, `cofinal` | Every matrix has a preimage. Each one-step expansion of the output is reachable in zero or more steps from the image of some one-step expansion of the input |

## Proof structure

1. [InlayStep](InlayStep.lean) treats 300 411 510 510, obtained by lifting P three levels. For arguments below C we use the previous interval proof. For C itself we use its fundamental sequence.
2. Theorem `Front.close` in [InlayClose](InlayClose.lean) appends a previously proved matrix lifted two levels. Theorem `diagonal` in [InlayLimit](InlayLimit.lean) derives the endpoint correspondence from the fundamental sequence obtained by iterating this operation.
3. Under 210, `add_all` in [InlayBranch](InlayBranch.lean) extends an already readable segment by any previously proved matrix lifted three levels. For a successor, copy a block containing the predecessor matrix. For a limit, use the fundamental sequence of the argument to bound matrix expansions from above.
4. Theorem `extend` in [InlayRun](InlayRun.lean) permits the same construction after appending one 310. Theorems `all_rows` and `end_closed` in [InlayEnd](InlayEnd.lean) treat any number of copies of 310 and their limit.

## Remaining range

By [inlay_partition](InlayCut.lean), the rest of [the first interval First](OmegaPartition.md) lies above R through 000 111 210 310, whose value is psi_0(U(U(W_1))). Higher intervals and rank preservation on the entire domain below SRO remain open here.
