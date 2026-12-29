[← Back](../README.md) | [Chinese (Simplified)](Width-zh-Hans.md) | [Chinese (Traditional)](Width-zh-Hant.md) | [English](Width.md) | [Japanese](Width-ja.md) | [Korean](Width-ko.md)

# Rank agreement and totality of the inverse

[Rank basics](Rank.md) | [Range of the original translation](Shield.md) | [Proof of the upper bound](WidthAgreement.lean) | [Fundamental sequence criterion](WidthClosure.lean)

[Common.complete_iff_agreement](WidthAgreement.lean) proves equivalence of the following two statements.

1. Every countable standard term has exactly one preimage under Ytosk evaluation. Every standard matrix is in the image of the inverse, and rank is preserved.
2. If a standard matrix M and a countable standard term a have the same rank, then the Ytosk value of M is a.

We consider matrices below SRO. We call statement 2 Agreement. Agreement itself was still open here. The separate upper bound on order type required in the earlier [Common.complete_iff](Common.lean) follows from statement 2.

## Deriving the upper bound

Let H be the order type of the matrices and L that of the terms. If H exceeds L, some standard matrix M has rank exactly L. Every expansion M[n] has rank below L. By Agreement, the rank of M[n] therefore equals the ordinal denoted by its value.

Apply [Width.marker](WidthExpand.lean). Let m be the length of M.

    W(x) = psi_x(0)
    k = m * (3 + 2*m) + 2 + 2*m
    evaluate(M[n]) < psi_0(W^(k+2)(1))

The superscript on the right counts iterations. This inequality is independent of the copy count n and assumes neither descent nor standardness of evaluation. The right-hand side is a standard term below L, so the supremum of rank(M[n]) + 1 over n is also below L. This contradicts M having rank L. The reverse inequality L <= H follows from [Common.lower](Common.lean).

## Why the bound is independent of the copy count

[Width.depth](Width.lean) is the maximum depth reached by recursively following the subscripts of terms in a sum. The interiors of arguments are treated separately. Normalization sf does not increase this depth. If all column subscripts v have depth at most k, [deep](Width.lean) bounds the depth of the evaluation by k+1 even inside arguments.

- [WidthEdge](WidthEdge.lean) classifies dependencies of v as the parent, a bump target, or a grandchild reached through the overlap child. Only the grandchild case requires adding 1 to the bound.
- [WidthPrefix](WidthPrefix.lean) bounds the number of returns to the uncopied prefix using the decrease in dependency rank.
- [WidthGate](WidthGate.lean) and [WidthCopy](WidthCopy.lean) handle copies with shifted row values. When an ancestor bumps to a new root, the grandchild read by that ancestor has smaller second component than the ancestor. This prevents depth from increasing by 1 at every copy.
- [WidthHorizontal](WidthHorizontal.lean) handles unshifted copies. Only a bump reads the next copy. The last child of the copy source in the original matrix is not an overlap child. Hence a grandchild read by the root cannot lead back to the next root at the same height.

## The remaining statement without ordinals

Write w for omega, W_i for psi_i(0), and U(x) for psi_w(x).

    t = U(W_w + 1)
    c = psi_0(t + U(W_1))
    d = psi_1(t + W_2)

[Width.critical](WidthShape.lean) tests whether a is a single term psi_0(b) greater than c with every additive principal summand of b strictly greater than d. A first discrepancy must occur at a term passing this test. Indeed, up to a first discrepancy there are cofinally many single terms all of whose argument summands are at least d. If the last summand of the candidate’s argument were at most d, no such term could lie strictly between the result of deleting it and the candidate.

By [Width.closure_iff](WidthClosure.lean), the following statement is equivalent to the goal on the full range.

> Take any countable standard term a passing the test above and any standard matrix M. If every term of the fundamental sequence of a occurs as the value of a standard matrix lexicographically below M, then a occurs at or below M.

The matrices representing the individual fundamental sequence terms can be chosen independently. They need not be immediate expansions of M. Uniqueness of preimages is also unnecessary.
