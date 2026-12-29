[← Back](../README.md) | [Chinese (Simplified)](Canopy-zh-Hans.md) | [Chinese (Traditional)](Canopy-zh-Hant.md) | [English](Canopy.md) | [Japanese](Canopy-ja.md) | [Korean](Canopy-ko.md)

# Extending the inverse of Ytosk evaluation to sums

[Previous interval](Arch.md) | [Inverse](CanopyOrder.lean) | [Domain and examples](CanopyChecked.lean) | [Remaining condition for rank preservation](CanopyReduction.lean)

Write w for omega, W_i = psi_i(0) and U(x) = psi_w(x).
The Lean entry point `Ytosk.Inverse.Canopy.run?` takes a `Term` from googology-lean and returns an `Option Mat`.

## Inputs and outputs

By [domain](CanopyChecked.lean), conversion succeeds for a countable standard term exactly in the following cases.

- The term is at most C = psi_0(U(W_w + 2)), already covered by [Arch](ArchCut.lean).
- The term has the following form, with standard terms x_i.

      psi_0(U(W_w + x_1) + ... + U(W_w + x_k))
      k >= 1,  C >= x_1 >= ... >= x_k > 0

In the second case start with 000. For each x_i, convert it using Arch, add 2 to the first entry of each column and append the result after 111 210.
When both methods apply, the results coincide ([extends_old, extends_new](CanopyOrder.lean)).

| List of x values | Output |
|---|---|
| 2 | 000 111 210 200 200 |
| 3 | 000 111 210 200 200 200 |
| 2, 1 | 000 111 210 200 200 111 210 200 |
| w | 000 111 210 200 300 |

[run_sound](CanopyOrder.lean) shows that the output is standard and Ytosk's Val recovers the input.
For any two successfully converted terms, reachability by a positive finite number of expansions is equivalent before and after conversion.
[reach](CanopyOrder.lean) gives the theorem for trio and [bms_reach](CanopyChecked.lean) for bmsAllL 2 from googology-lean.

## An expansion differing from the fundamental sequence term at the same index

    P = 000 111 210 200 200
    A = P 111 210 200
    t = U(W_w + 2)
    R = U(W_w)
    a = psi_0(t + U(W_w + 1))

Here n counts copies in the matrix, and ψ fundamental sequences are also indexed from 0.
When the final 200 disappears, the last remaining 111 210 takes a different value from an internal 111 210.

| n | expand A n | Ytosk value | a[n] |
|---|---|---|---|
| 0 | P | psi_0(t) | psi_0(t) |
| 1 | P 111 210 | psi_0(t + U(W_1)) | psi_0(t + R) |
| 2 | P 111 210 111 210 | psi_0(t + R + U(W_1)) | psi_0(t + R + R) |

By [branch_between](CanopyStep.lean), the following holds in this example for all n >= 1.

    a[n-1] < evaluate (expand A n) < a[n]

For every nonempty matrix obtained by conversion, [interleave](CanopySup.lean) shows that the expansion values on the two sides are mutually cofinal.
Entry i in bmsAllL 2 corresponds to i+1 copies.
By [value_sup](CanopySup.lean) the ordinal denoted by the input equals the supremum of the successors of the ordinals obtained by evaluating these matrices.

## Converting the fundamental sequence terms themselves

Varying the final 1 in the example gives the following results regardless of prefix length.

- For final argument 1 and copy count n >= 1, the strict inequalities above hold ([last_one](CanopyExact.lean)).
- For final argument y+1 with y > 0, converting a[n] gives expand A n for every n >= 0 ([successor_commutes](CanopyExact.lean)).
- For a final argument greater than 1, including a limit, all positive-index fundamental sequence terms and matrix expansions belong to the conversion correspondence ([images](CanopyBridge.lean)).

In this last case let B(n) be the matrix obtained from a[n].
By [sandwich](CanopyBridge.lean), for each k >= 0 there exist k < i < j with the following reachability relations. Each arrow means a positive finite number of trio expansions.

    B(j+1)  -->  expand A i  -->  B(k+1)

This comparison concerns reachability of the matrices themselves and uses no assumption of rank preservation.

## What remains for rank preservation

The supremum above uses Ytosk values of the expanded matrices.
Agreement with matrix rank is proved throughout the interval through C. At this stage the general case above C remains open.

By [rank_iff](CanopyReduction.lean), rank preservation for every standard matrix up to 000 111 210 210 is equivalent to the following condition Tails.

- Consider standard matrices strictly between 000 111 210 200 200 and 000 111 210 210 formed by appending one or more copies of 111 210 to `trunk S`.
- Assume `Good S`. Each block has nonempty contents with an expansion-tree proof, and the corresponding term for the whole matrix is standard.
- For each such matrix, the entire expansion tree starting there must be `Certified`. Evaluating the final 111 210 alone is insufficient.

The full interval through this endpoint differs from the set of inputs handled by `run?` here.
