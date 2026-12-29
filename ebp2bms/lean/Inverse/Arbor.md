[← Back](../README.md) | [Chinese (Simplified)](Arbor-zh-Hans.md) | [Chinese (Traditional)](Arbor-zh-Hant.md) | [English](Arbor.md) | [Japanese](Arbor-ja.md) | [Korean](Arbor-ko.md)

# Rank preservation through 000 111 210 210 110 221 320

[Previous interval](Arch.md) | [Condition resolved here](Canopy.md) | [Theorem for the entire interval](ArborFinal.lean) | [Next interval](OmegaPartition.md)

[ArborTop.lean](ArborTop.lean) proves `Tails`, the condition left open at the end of [Canopy](Canopy.md).
Each row below now gives a correspondence between **all standard matrices** up to the matrix on the left and **all countable standard terms** up to the term on the right.
Write w for omega, W_i = psi_i(0) and U(x) = psi_w(x).

| Matrix endpoint | Term endpoint | Proof |
|---|---|---|
| 000 111 210 200 200 | psi_0(U(W_w + 2)) | [ArchCut](ArchCut.lean) |
| 000 111 210 210 | psi_0(U(W_w + W_1)) | [ArborCut](ArborCut.lean) |
| 000 111 210 210 110 221 320 | psi_0(U(W_w + W_1) + psi_1(U(W_2))) | [ArborFinal](ArborFinal.lean) |

## Conversion and rank

In Lean import `Inverse.ArborFinal` and use `Ytosk.Inverse.Canopy.Larger`.
The results below are in [ArborFinal.lean](ArborFinal.lean). None requires the global assumptions `Desc3` or `EvalCof`.

| Name | Result |
|---|---|
| `formula`, `run_top` | Expression for the upper endpoint and its conversion |
| `segment_domain`, `run_iff` | Domain of the interval inverse `segment.run?` and characterization of the output via Ytosk's `Val` |
| `rank_all` | Every matrix evaluates to a standard term denoting its rank |
| `rank_val` | The output matrix embedded in `bmsAllL 2` from googology-lean has rank equal to `Term.val` of the input |
| `succeeds`, `search_iff` | With enough steps, `search` from SRO succeeds and agrees with the interval inverse |
| `locate_iff_rank` | Prefix search `Locate.run` returns a candidate if and only if ranks agree, provided either input or candidate lies in the interval |
| `cofinal` | For any one-step expansion of the output, we can choose a one-step expansion of the input whose image reaches that matrix in finitely many steps, possibly zero |
| `onto` | Every standard matrix in the interval has a preimage under prefix search |

This makes no general claim about single expansions at equal indices. In the [example with last argument 1](CanopyExact.lean), the value lies between adjacent fundamental sequence terms.
For the earlier direct sum conversion `Canopy.run?`, [direct_rank and direct_locate](ArborCut.lean) prove rank preservation and agreement with prefix search. Use `Canopy.Larger.segment.run?` for the entire interval.

## Proof of Tails

Each M_i is a nonempty standard matrix with an expansion-tree proof and value x_i. The operation lift2 adds 2 to the first entry of every column.

    P = 000 (111 210 lift2(M_1)) ... (111 210 lift2(M_k))
    A = U(W_w + x_1) + ... + U(W_w + x_k)

Assume psi_0(A) is standard. Set R = U(W_w). For n >= 0 the difference between the two rows below is crucial.

| Matrix | Ytosk value |
|---|---|
| P (111 210)^(n+1) | psi_0(A + R*n + U(W_1)) |
| P (111 210)^(n+1) 111 | psi_0(A + R*(n+1)) |

A final 111 changes the contribution of the preceding 210. This gives matrices representing the fundamental sequence even when the contents of a block disappear.
The earlier [Arch](Arch.md) treated the case where every M_i is 000.

1. [ArborBase](ArborBase.lean) and [ArborPath](ArborPath.lean) extend the prefix to arbitrary sequences of blocks and prove the copying and column evaluation formulas.
2. The theorem `blocks_end` in [ArborFocus](ArborFocus.lean) splits on whether the last M_i represents a successor or a limit. For successors whose contents disappear, use the second row above. For limits use the fundamental sequence of M_i itself. [ArborResolve](ArborResolve.lean) applies these results to internal expansions.
3. In [ArborRows](ArborRows.lean) and [ArborDiagonal](ArborDiagonal.lean) we extend a proof through P to a proof through P followed by any positive number of copies of 111 210.
4. The theorem `complete` in [ArborTop](ArborTop.lean) uses well-founded induction on matrix reachability. P is smaller than the matrix with the tail appended, so the induction hypothesis supplies the proof for P needed in the previous step. This establishes `Tails`.
5. The theorem `large_solved` in [ArborNext](ArborNext.lean) treats appending 110 221 320 to a sufficiently large prefix satisfying the conditions. Applying it to 000 111 210 210 gives the last row.

## Remaining interval

By [arbor_partition](ArborFinal.lean) the part still open in the first interval of [OmegaPartition](OmegaPartition.md) is

    above 000 111 210 210 110 221 320
    through 000 111 210 310

Its upper endpoint has value psi_0(U(U(W_1))). Higher intervals also remain open at this stage, so the proof of rank preservation below SRO is still incomplete.
