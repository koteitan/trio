[← Back](../README.md) | [Chinese (Simplified)](Pier-zh-Hans.md) | [Chinese (Traditional)](Pier-zh-Hant.md) | [English](Pier.md) | [Japanese](Pier-ja.md) | [Korean](Pier-ko.md)

# Intervals containing (000)(111)(210)

[Rank proof](../../../rank.md) | [Previous interval](Mountain.md) | [Examples](PierExamples.lean)

Put W_a = psi_a(0), b = psi_w(W_1) and P = (000)(111)(210).
In Lean we proved inverse conversion and rank preservation on both intervals, including the endpoints.

| Interval | Preimage of upper endpoint | Inverse |
|---|---|---|
| 0 to psi_0(b) | P | [Beacon.segment.run?](BeaconCut.lean) |
| 0 to psi_0(b + psi_1(b)) | P (110)(221)(310) | [PierCut.segment.run?](PierCut.lean) |

For both intervals run_iff proves equivalence with Ytosk's Val, rank_val identifies the rank in bmsAllL 2 from googology-lean with Term.val, and search_iff proves equivalence with search from SRO. None assumes descent or cofinality beyond the interval.

## Expanding the final (210)

Set t(0) = 0 and t(n+1) = psi_0(psi_w(t(n))).
[Beacon.run_tower](BeaconCut.lean) identifies the preimage of t(n) with expansion n of P.

| n | Expansion n of P |
|---|---|
| 0 | Empty matrix |
| 1 | (000)(111) |
| 2 | (000)(111)(200)(311) |
| 3 | (000)(111)(200)(311)(400)(511) |

[Beacon.step](Beacon.lean) generalizes the operation that produces the next row of this table.
Increase the first entry of every column in the previous row by 2 and prepend (000)(111).
On the term side, fundamental sequence term n of psi_0(b) is t(n+1).
Thus expansion and fundamental sequence indices differ by one.

## Other prefixes

[PierTree.lean](PierTree.lean) replaces P by any prefix satisfying [Pier.Start](Pier.lean).
[Gaps.High.pier](PierGaps.lean) applies this to every High prefix starting with (000)(111)(211).

The three assumptions of [Gaps.complete_above_pier](PierGaps.lean) remain for the full domain.
In particular, expanding the suffix (110)(221)(320) can yield another marker beneath a marker, as in (110)(221)(310)(421). The recurrence in the table then needs modification.
