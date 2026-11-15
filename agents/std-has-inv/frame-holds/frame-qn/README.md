[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# frame-qn

the three fields of the frame `t = 1`, `q ≠ r` hold at every standard matrix (`HFrameQN`)

Status: 🚨 open

## Lemma

For every standard `N` (`≠ SRO`, `≠ []`) and every `σ`, `rk` with `Cons N σ`, `Rk N rk`, `Good3 N σ`: `AbsDSX N σ rk`,
`AbsUS N σ rk`, `TPLoSX N σ rk`.

The three fields speak of the last column `x` of `N` when row 1 of `x` is nonzero, row 2 is zero, `r = P_1(x)` and
`P_0(x) ≠ r`. Write `o(r) = ψ_μ(b)` and `seed = o_{N.take x}(r)` (Lean: `(drop1 N x rk).o r`). `D` is the set of
calls that depend on `x` (`DepX N x`).

- `AbsDSX`: at a `v` call `i < x` of `D` with rows 1, 2 nonzero, `W = bumpW(i)` with a hole at the level `μ`
  (`OHole W`, `holeLev W = μ`): every summand `t` of `v(P_1 i)` with `t < W` has `t < fsD(W, seed)`, or `i` has the
  bad shape (`BadShape1 N i`) and `W = o(r)`.
- `AbsUS`: at a `v` call `i < x` of `D` that upgrades to `k`, `W = last v(k)` with a hole at the level `μ`: every
  summand `t` of `v(P_1 i)` with `t < W` has `t < fsD(W, seed)`.
- `TPLoSX`: at an `o` call `c < x` of `D` with `o(c) = ψ_s(y)`, no summand of `y` below `Ω_{s+1}`, the last summand
  of `y` equal to `Ω_a` with `a` not a successor, `OHole a`, `holeLev y = μ`: `s < fsD(a, seed)` (Lean:
  `¬ Ω_{fsD(a, seed)} < Ω_{s+1}`), or there is a `v` call `i < x` of `D` with the bad shape, `c` equal to
  `m = P_0(i)` or a row-0 ancestor of it, `a = bumpW(i) = o(r)` and `¬ v(P_1 i) < s`.

Lean: `HFrameQN` (`V3AFrSplit.lean`), `AbsDSX`, `TPLoSX`, `BadShape1` (`WfQnE2.lean`), `AbsUS` (`V3SeedFields.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- The three fields are read by one theorem only, `V3Main.qn_carrierV3`, at the matrix `M` of the expansion step
  `t = 1`, `q ≠ r` (see the parent). There they give the absorption and the low-part comparison at every index
  `ζ ≥ seed` (`hADζX_of_absDSX`, `hAUζ_of_absUS`, `WfQnH3.tplB_of_tpLoSX`).
- All three are statements of one kind: a term (`t`, or the subscript `s`) below `X` is not in the interval
  `[fsD(X, seed), X)`.
- Measured (`../probe_fields.py`, `../cap6000.json`: 6,000 random matrices from each of the 79 sets below 100 MB,
  130,016 frames `t = 1`, `q ≠ r`): `adsx` 0 failures in 212,833 instances, `aus` 0 in 39,954, `tplosx` 0 in
  458,103. The forms without the bad-shape disjunct fail: `AbsDS` in 3,360 of these instances, `TPLoS` in 6,720.
- **How much of each field is a fact about terms.** Classification of the instances (`../cap_cls.json`: 6,000 from
  each of `d3s`, `deep2`, `graftB`, `ext1`, `e3exp`, `Cprime` and all of `graftQ1`; 17,995 frames):
  - `adsx`, 21,662 instances, `W = ψ_a(b)`: 304 hold by the bad-shape disjunct. In 12,048 the summand is below
    `Ω_a` and `b ≠ 0`; then `t < Ω_a ≤ fsD(W, η)` for every `η`, no fact about the matrix is needed. In 7,293
    `W = Ω_a`; of these 2,476 have `t < fsD(W, 0)`, 864 have `t < fsD(W, 1)`, 3,953 need the value of the seed. In
    2,017 the summand has the subscript `a` too, `t = ψ_a(c)`; of these `c` is a sum-prefix of `b` in 344,
    `c < fsD(b, 0)` in 1,520, `c < fsD(b, 1)` in 14, and 139 need the value of the seed.
  - `aus`, 3,340 instances: 2,471 below `Ω_a` with `b ≠ 0`; 867 with `W = Ω_a`, of which 864 need the value of the
    seed; 2 with the same subscript, both `c < fsD(b, 1)`.
  - `tplosx`, 39,263 instances: 608 hold by the bad-shape disjunct; `s` is a sum-prefix of `a` in 13,048;
    `s < fsD(a, 0)` in 22,158; `s < fsD(a, 1)` in 577; 2,872 need the value of the seed.
  So no field reduces to a fact about terms: each has instances that hold only because of the value of the seed.
- Smallest instance that needs the seed (`python3 ../dump.py '(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)'`):
  `x = 6`, `r = 0`, `μ = 0`, `c = 2`, `o(c) = ψ_ω(Ω_{Ω_1})`, so `s = ω`, `a = Ω_1`, `fsD(a, seed) = seed`
  `= o_{N.take x}(0) = ψ_0(Ω_{Ω_{ω^2}})`. The field says `v(c) < o_{N.take x}(r)` here.
- When `W = Ω_{μ+1}` (resp. `a = Ω_{μ+1}`) the fields say: the summands of `v(P_1 i)` below `Ω_{μ+1}` (resp. the
  subscript `v(c)`) are below the value of `r` after the drop. A summand with a subscript below `μ` is below
  `Ω_μ ≤ seed`; the content is at the summands `ψ_μ(c)`: `c` is below the argument of `o_{N.take x}(r)`.
- The bad shape is real and was found by measurement (`tmp/wf/WfQnE/notes.md`): a bump call `i` with
  `P_0(i) = P_1(i)`, no counted child, `bumpW(i) = o(r)`, and a summand of `v(P_1 i)` in `[o(r)[seed], o(r))`. A
  proof of `AbsDSX` has to show that every failure of the absorption has this shape; no argument for this is
  known.
- A proof in the present form may use only `Std N`, `Cons`, `Rk`, `Good3` (see the parent: `Inv3V3 N` is proved
  from `HFrameV3`). Route: move the three fields to the inputs of the step `t = 1`, `q ≠ r` (`t1-qn-inputs`), where
  `StepCtx3 M ρ rk` gives `Inv3V3` of `M` and of `M.take x` and the drop relations `PO`, `PV2` between them.
- **False form: the seed replaced by `E_μ = ψ_μ(Ω_{μ+1})`** (a form that speaks of the values of `N` only; the
  seed is at least `E_μ`, `seedGeE_of_ctx`). It fails on standard matrices: `adsx` in 2,405 of 209,473 instances,
  `aus` in 160 of 39,954, `tplosx` in 4,206 of 451,383 (`../cap6000_live.json`). Smallest counterexample, 13
  columns, standard:
  `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)`: `x = 12`, `r = 0`,
  `μ = 0`, `i = 10`, `W = Ω_1`, the summand `t = v(9) = ψ_0(Ω_{ω^2})` of `v(P_1 i)` is above `E_0 = ψ_0(Ω_1)` and
  below the seed `ψ_0(Ω_{Ω_t} + ψ_t(Ω_{t + ω^2}))`. Here `t = v(4)` for the child 4 of `r` on the path to `x`,
  and the seed is above `t` because `o_{N.take x}(4) = ψ_t(…)` is a summand of its argument.
- **Not a matter of history, as far as tested**: 0 failures of the three fields on non-standard structurally
  valid matrices, with or without `Good3` and the carried fields of `Inv3V3` (numbers in the parent). The bad-shape
  disjunct is used there too (`../nonstd_bad.json`: mutations of 60 standard bad-shape matrices of `graftQ1`, 2,302
  non-standard matrices, `adsx` 4,732 instances of which 2,125 by the disjunct, `tplosx` 7,146 of which 4,250).
  `aus` has few non-standard instances (197 in all). A proof by the structure of the matrix alone (`SInv`, `Cons`)
  is therefore a candidate route; it was not attempted.
- Structure that such a proof can use (from `SibDec` and the definition of the bump child, not checked in Lean):
  the bump child of a column is its last child, and `x` is the last column. So for a bump-type row-0 ancestor
  `m` of `x`, either `m` has no bump child and `bumpW(m) = ω`, or its bump child is an ancestor of `x` and
  `bumpW(m)` contains the hole. A summand of `v(P_1 i)` that comes from a complete subtree to the left enters
  only through an upgrade (`last v(k)`).
- `seedGeE_of_ctx`, `qn_carrierV3_of_inputs` (`V3AFrStep.lean`): the seed bound and the consumer in the form
  that takes the three fields as inputs of the step.
