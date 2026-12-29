[← Back](../README.md) | [Chinese (Simplified)](Mountain-zh-Hans.md) | [Chinese (Traditional)](Mountain-zh-Hant.md) | [English](Mountain.md) | [Japanese](Mountain-ja.md) | [Korean](Mountain-ko.md)

# Consecutive columns with third entry 1

[Proof strategy](../../../rank.md) | [Previous interval](Normal.md) | [Examples](ParadeExamples.lean)

Let w be the least infinite ordinal and W_a = psi_a(0). P denotes (000)(111).
For each endpoint below, Lean proofs establish the inverse, rank agreement, cofinality and correctness of search on the closed interval from 0 through the endpoint.
The proofs assume neither global descent nor global cofinality.

| Upper endpoint | Matrix | Inverse |
|---|---|---|
| psi_0(W_w + W_2) | P (110)(221)(220) | [Badge.segment](BadgeCut.lean) |
| psi_0(W_w + W_w) | P (111) | [Mountain.segment](MountainCut.lean) |
| psi_0(psi_w(1)) | P (200) | [Parade.segment](ParadeCut.lean) |

In [ParadeCut.lean](ParadeCut.lean), run_iff characterizes the result by Ytosk's Val.
rank_val identifies the bmsAllL 2 rank in googology-lean with Term.val.
search_iff shows that search from SRO gives the same result with enough steps.

## Expanding the final marker

Let M(k) be (000) followed by k copies of (111). Expansion k of P (200) gives M(k).
For every natural k, [Parade.run_line](ParadeCut.lean) identifies the preimage of psi_0(W_w * k) with M(k).
At k = 0 this gives (000).

For instance, expanding M(3) with three copies gives the following matrix.

```text
(000)(111)(111) (110)(221)(221) (220)(331)(331)
```

[Tags.lean](Tags.lean) treats markers like (221) and (331) directly under parents with finite subscripts.
A run of k markers at the same depth contributes W_w * k.
In [Flights.lean](Flights.lean), expand_band computes copies of the parent and markers and trail_run tracks their normalization.
The example above evaluates to psi_0(W_w * 2 + psi_2(W_w * 2)).

## Comparison with fundamental sequences

Expanding the last marker need not produce the fundamental sequence of the corresponding term exactly.
Remove both final (331) columns in the preceding example to obtain the following matrix.

```text
(000)(111)(111) (110)(221)(221) (220)
```

Its value psi_0(W_w * 2 + W_2) equals term 2 of the fundamental sequence for the term corresponding to M(3).
It has the two-copy expansion as a prefix and is itself a prefix of the three-copy expansion.

In [MountainWall.lean](MountainWall.lean), between_trail and trail_piece construct this intermediate matrix for general depths and copy counts.
Wall.up proves that normalization at the parent preserves the correspondence with the fundamental sequence.
In [MountainRoot.lean](MountainRoot.lean), Wall.solve uses the intermediate matrix to prove cofinality for both terms and matrices.
Thus induction also covers every intervening standard matrix.

[Gaps.complete_above_parade](ParadeGaps.lean) collects the remaining cases of the global proof.
