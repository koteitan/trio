[← Back](../README.md) | [Chinese (Simplified)](Grove-zh-Hans.md) | [Chinese (Traditional)](Grove-zh-Hant.md) | [English](Grove.md) | [Japanese](Grove-ja.md) | [Korean](Grove-ko.md)

# Inverse and rank preservation through 000 111 210 200 111 210

[Remaining inputs in the full domain](Width.md) | [One more step up to A(w+1)](OmegaBundle.md) | [Previous interval](Weak.md) | [Interval theorem](GroveCap.lean) | [Converting the term in parts](GroveConvert.lean) | [Global goal](Forest.lean)

Three digits denote a column. Write w for omega, W_i for psi_i(0) and U(x) for psi_w(x).

    F = 000 111 210 200
    t = U(W_w + 1)
    D = F 111 210
    c = psi_0(t + U(W_1))

By [Diagonal.run_iff](GroveCap.lean) the interval inverse pairs standard matrices up to D with standard terms from 0 through c, inclusive, according to Ytosk's Val.
In the same file rank_val identifies the bmsAllL 2 rank of the output matrix with Term.val of the input.
By locate_iff_rank, if the input term is at most c or the candidate matrix at most D, prefix search returns that matrix exactly when ranks agree.

## Converting the input in parts

For inputs of the following form we can convert each x_i independently.

    psi_0(t + U(x_1) + ... + U(x_k))

Suppose each x_i is below W_1. By [valid_iff](GroveConvert.lean) the term above is standard exactly under the following conditions.

1. Every x_i is standard and satisfies x_i < c.
2. x_1 >= ... >= x_k. Consecutive values may coincide.

[convert?](GroveConvert.lean) checks these conditions. If they hold, start with F. For each x_i append a column 111 and then its preimage with the first entry of each column increased by 2.

```lean
import Inverse.GroveConvert
open Ytosk Ytosk.T Ytosk.Inverse.Grove.Diagonal

#eval convert? [one,z]
-- some [(0,0,0),(1,1,1),(2,1,0),(2,0,0),(1,1,1),(2,0,0),(1,1,1)]
#eval convert? [z,one]
-- none
```

convert_spec gives agreement with the interval inverse, convert_rank gives rank preservation and Valid.search gives agreement with prefix search.
The [construction proof](GroveAssembly.lean) uses arbitrary repetition of smaller matrices to prove that the entire output is standard.

## Expansions near the upper endpoint

Write M[n] for BM4 expansion with n copies.

| M | Value |
|---|---|
| F | psi_0(t) |
| F 110 221 320 300 220 | psi_0(t + W_2) |
| F 111 | psi_0(t + W_w) |
| F followed by n copies of 111 | psi_0(t + W_w * n) |
| F 111 200 | psi_0(t + U(1)) |
| D | c |

- [GroveTower](GroveTower.lean) handles the expansion of 220 into copies of four columns with increasing depth only. With b(0) = 0 and b(n+1) = psi_1(t + b(n)), expansion n has value psi_0(t + b(n)). The theorem line_run in [GroveCut](GroveCut.lean) obtains this matrix by prefix search.
- In [GroveHigh](GroveHigh.lean) expansion of 111 increases both depth and subscript. Expansion n+2 has value psi_0(t + psi_(n+1)(t)). Expansion 0 is empty and expansion 1 is F.
- By expansion and fs_eq in [GroveMarkers](GroveMarkers.lean), expansion n of F 111 200 appends n copies of 111 to F and its value agrees with term n of the fundamental sequence.
- In [GroveCap](GroveCap.lean), iter_tree shows that D[n+1] has value a(n), where a(0) = psi_0(t + W_w) and a(n+1) = psi_0(t + U(a(n))). The theorem iter_run identifies the preimage of a(n) with D[n+1].

## Remaining global condition

Peak.rule in [GroveStandard](GroveStandard.lean) allows appending 110 221 320 300 220 to any qualifying prefix, generalizing the case of F.
By [Diagonal.complete_above](GroveCap.lean) the global goal Forest.Complete is equivalent to the following proposition.

    For every standard matrix B, assuming the result for all smaller matrices,
    if Weak.Blocks.Pending Peak.rule B and rank D < rank B,
    then evaluate B is standard and rank B = BMRank.value (evaluate B).

This final general statement remains unproved at this stage.
