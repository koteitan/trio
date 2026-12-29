[← Back](../README.md) | [Chinese (Simplified)](OmegaBundle-zh-Hans.md) | [Chinese (Traditional)](OmegaBundle-zh-Hant.md) | [English](OmegaBundle.md) | [Japanese](OmegaBundle-ja.md) | [Korean](OmegaBundle-ko.md)

# One more fundamental sequence step through A(w+1)

[Original map and conversion through two steps](Index.md) | [Proved interval](Grove.md) | [Conversion function](OmegaBundleConvert.lean) | [Remaining rank condition for the original map](OmegaBundleSup.lean)

Let w denote omega, W = psi_w(0), W_i = psi_i(0) and U(x) = psi_w(x).
Put A(b) = psi_0(W_b). Write T(b,n) for fundamental sequence term n of A(b+1), so
T(w,n) = psi_0(U^(n+1)(0)). The superscript on U denotes iteration.
Brackets denote the googology-lean fundamental sequence starting at index 0.

## Usage

```lean
import Inverse.OmegaBundleChecked
open Googology.Notation.ExBuchholz
open Ytosk.Inverse.Index.NextLayer.Deeper

#eval convert? (Input.term ⟨0,0,2⟩).1
-- some [(0,0,0),(1,1,1),(2,1,0),(2,1,0),(1,1,1)]
#eval convert? Term.tw
-- some [(0,0,0),(1,0,0)]
#eval convert? Term.tW
-- none
```

The input is a Term. For examples, Input.term ⟨n,i,j⟩ constructs T(w,n+2)[i][j].
[decode](OmegaBundleDecode.lean) recovers the number of iterations of U, the subscript and fundamental sequence indices from the term.
Reconstruct the input from the recovered numbers and accept only an exact match.

By [accepted_iff](OmegaBundleConvert.lean) a countable standard term is convertible exactly when it satisfies one of these conditions.
Write g for the preceding conversion and h for the present one.

- It is convertible by g.
- It is at most [the upper endpoint c of Grove](Grove.md).
- It is a fundamental sequence term of some term convertible by g and at most A(w+1).

extends_old proves that all outputs of g are preserved.
[original_goal](OmegaBundleChecked.lean) proves agreement with the original exbToTrio at positive subscripts.
Use the previous correction at A(0).
Pair.val gives agreement with Ytosk's Val. Pair.reach shows that conversion preserves and reflects reachability in one or more expansions.
Pair.compare_rank identifies the rank comparisons.

## Where cofinality holds

By [cofinal_iff](OmegaBundleChecked.lean) and [Pair.closed_iff](OmegaBundleCofinal.lean),
the following are equivalent for any term a convertible by h.

1. Either a lies in the domain of [the one-step conversion f](Index.md), or a is at most c, or a is convertible by g and at most A(w+1).
2. Every fundamental sequence term of a is convertible by h.
3. For every expansion M of h(a), some fundamental sequence term b of a has h(b) reaching M in zero or more expansions.

In particular, for T(w,n+2)[i][j] this holds exactly for j = 0 or 1 when i = 0 and for j = 0 when i > 0 (fresh_iff).
The term T(w,2)[0][2] is convertible by h but fails condition 3. Here [Pair.missing](OmegaBundleCofinal.lean) also gives an expansion outside the image of h.

## Handling fundamental sequence term 0

[GroveIndex](GroveIndex.lean) proves that no output of g lies strictly between these two matrices.
The smaller is the image of T(w,1) and the larger the image of T(w,2)[0].

    000 111 210 111
    000 111 210 300

Let B(n) append (d,1,0) in order for depths 2 through n+1 to 000 111. In particular, B(0) is 000 111.
H(n) appends (n+2,1,0) and (n+3,0,0) to B(n) and is the image of T(w,n+2)[0].
D(n,k) is expansion k of H(n), using k+1 copies in BM4.
Set I(n,k) = h(T(w,n+2)[0][k]).

| Matrix | Columns after B(n) | Argument before applying U n+1 times and wrapping in psi_0 |
|---|---|---|
| D(n,k) | k+1 copies of (n+2,1,0) | W*k + W_1 |
| I(n,k+1) | k+1 copies of (n+2,1,0) followed by 111 | W*(k+1) |

I(n,0) is the image of T(w,n).
[OmegaBundleSteps](OmegaBundleSteps.lean) gives the expansion formulas on both sides.
[OmegaBundleSearch](OmegaBundleSearch.lean) proves the following strict order.

    I(n,k) < D(n,k) < I(n,k+1)

Here < means that one or more expansions reach the left matrix from the right.
[Joined.closed](OmegaBundleClosed.lean) combines this result with the positive index cases to prove successful prefix search for every expansion on either side at every input of g through A(w+1).

## Remaining conditions for rank agreement

In [OmegaBundleRank](OmegaBundleRank.lean), rank_iff reduces rank preservation on the whole domain of h equivalently to preservation for two families.

- Images of T(b,n+1)[i] for b > w.
- Images of T(w,n+2)[i][j] with j >= 2 if i = 0 and j >= 1 if i > 0.

In [OmegaBundleSup](OmegaBundleSup.lean), original_iff gives another necessary and sufficient condition for rank preservation by the original exbToTrio at every positive subscript.
For each b, take the term sequence u and the corresponding matrix sequence f below.

| b | u(n) | f(n) |
|---|---|---|
| w | psi_0(U^(n+1)(W*2)) | B(n) followed by two copies of (n+2,1,0) and 111 |
| Strictly between w and epsilon_0 | T(b,n+1)[0] | g(u(n)) |

Write P(n) for the rank of u(n) and Q(n) for the rank of f(n). The condition is that both inequalities below hold for every b.

    For every i, some j satisfies Q(i) <= P(j)
    For every i, some j satisfies P(i) <= Q(j)

This follows because A(b+1) has rank sup_n (P(n)+1) and its image has rank sup_n (Q(n)+1).
There is no need to assume pointwise equality P(n) = Q(n). Proving both inequalities for all b remains open here.
