[← Back](../README.md) | [Chinese (Simplified)](Fan-zh-Hans.md) | [Chinese (Traditional)](Fan-zh-Hant.md) | [English](Fan.md) | [Japanese](Fan-ja.md) | [Korean](Fan-ko.md)

# Rank preservation through (000)(111)(210)(200)

[Previous interval](Pier.md) | [Correctness of search](Locate.md) | [Lean theorems](FanCut.lean)

Write W_x = psi_x(0), w = omega and U(x) = psi_w(x).
The upper endpoint M = (000)(111)(210)(200) has value C = psi_0(U(W_w+1)).
The following results hold for every standard term from 0 through C, inclusive.

- Fan.run_iff relates the output of Fan.segment.run? to Ytosk's Val for standard matrices in this interval.
- By Fan.rank_val the bmsAllL 2 rank of the output equals Term.val of the input.
- Locate.Fan.rank_iff also characterizes prefix search from SRO by equality of ranks.

## Fundamental sequence at the upper endpoint

[MarchLine.lean](MarchLine.lean) computes expansion n of M. It is P(n) = (000) followed by n copies of (111)(210).
Put R = U(W_w) and B = U(W_1). Then

    value of P(n+1)      = psi_0(R*n+B)
    value of P(n+1)(111) = psi_0(R*(n+1))

The second value is entry n+1 of the fundamental sequence of C. It lies between the first value and that of P(n+2).
[FanTop.lean](FanTop.lean) also covers all expansions below this sequence.

## Applications outside the interval

For any k and 0 < x < C, [encode_run](LocateExponents.lean) constructs the preimage of F(k,w^x) from the summands of x. For F see the [search description](Locate.md).
For x <= C of cofinality w, [ladder](LocateLimit.lean) extends the correspondence to expansions of both input and output. Rank equality outside the interval needs a separate proof.

[complete_above_fan](FanGaps.lean) divides the global goal into three cases by matrix shape. Above the proved interval, Snoc.Ready remains to be shown in each case.
