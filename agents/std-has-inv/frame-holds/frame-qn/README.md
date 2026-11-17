[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# frame-qn

the three fields of the frame `t = 1`, `q ≠ r` hold at every standard matrix (`HFrameQN`)

Status: 🚨 open

## Lemma

Since 2026-11-17 these three facts are asked only at a matrix `M` with `Inv3V3` of `M` and of its prefixes (the new `HFrameV3`, `../README.md`), not at every standard matrix with `Cons`, `Rk`, `Good3`; the former statement follows.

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

`hFrameQN_of_H` (`V3AFrTerm.lean`) proves it from `HFrameQNH`: `AbsDSX` and `AbsUS` only at the instances where
the absorbing term is `W = Ω_a`, or `W = ψ_a(b)` and the summand is at least `Ω_a`.

Lean: `HFrameQN` (`V3AFrSplit.lean`), `AbsDSX`, `TPLoSX`, `BadShape1` (`WfQnE2.lean`), `AbsUS` (`V3SeedFields.lean`),
`HFrameQNH`, `AbsDSXH`, `AbsUSH`, `lt_fsD_of_lt_om`, `hFrameQN_of_H` (`V3AFrTerm.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- The three fields are read by one theorem only, `V3Main.qn_carrierV3`, at the matrix `M` of the expansion step
  `t = 1`, `q ≠ r` (see the parent). There they give the absorption and the low-part comparison at every index
  `ζ ≥ seed` (`hADζX_of_absDSX`, `hAUζ_of_absUS`, `WfQnH3.tplB_of_tpLoSX`).
- All three are statements of one kind: a term (`t`, or the subscript `s`) below `X` is not in the interval
  `[fsD(X, seed), X)`.
- Measured (`../probe_fields.py`, `../cap40000_live.json`: at most 40,000 random matrices from each of the 79 sets
  below 100 MB, 528,081 frames `t = 1`, `q ≠ r`): `adsx` 0 failures in 851,756 instances, `aus` 0 in 139,923,
  `tplosx` 0 in 1,703,429. The forms without the bad-shape disjunct fail: `AbsDS` in 15,352 of these instances,
  `TPLoS` in 30,704.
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
  seed is at least `E_μ`, `seedGeE_of_ctx`). It fails on standard matrices: `adsx` in 8,204 of 836,404 instances
  (those that do not hold by the bad-shape disjunct), `aus` in 890 of 139,923, `tplosx` in 13,394 of 1,672,725
  (`../cap40000_live.json`). Smallest counterexample, 13
  columns, standard:
  `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)`: `x = 12`, `r = 0`,
  `μ = 0`, `i = 10`, `W = Ω_1`, the summand `t = v(9) = ψ_0(Ω_{ω^2})` of `v(P_1 i)` is above `E_0 = ψ_0(Ω_1)` and
  below the seed `ψ_0(Ω_{Ω_t} + ψ_t(Ω_{t + ω^2}))`. Here `t = v(4)` for the child 4 of `r` on the path to `x`,
  and the seed is above `t` because `o_{N.take x}(4) = ψ_t(…)` is a summand of its argument.
- **The fields need carried fields of `N`.** `AbsDSX` and `TPLoSX` are false on the 11-column matrix `N₂` =
  `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,1,0)(2,1,0)(3,2,1)(4,2,1)(5,1,0)` (built by hand; `python3 ../dump.py` shows it): `x = 10`,
  `r = 0`, `μ = 0`, `i = 8`, `W = bumpW(8) = Ω_1`, `P_1(8) = 7`, column 7 upgrades to 1 and
  `v(7) = v(1) = ψ_0(Ω_{Ω_1}) = t`; the seed is `ψ_0(Ω_{t + ω^2})`, which is below `t` because `Ω_{Ω_1}` is above
  `Ω_{t + ω^2}`. The bad-shape disjunct does not apply (`W ≠ o(r)`). `TPLoSX` fails at `c = 1` and `c = 7`
  (`s = t`, `a = Ω_1`). `N₂` is not standard (already its 7-column prefix is not); it has every structural field
  and `cons`, `rank`, `good`; it fails `vs`, `fc3`, `vra` (`tmp/wf/WfInvX/audit.py`). What goes wrong is the
  value `v(1) = ψ_0(c)` with `c = Ω_{Ω_1}` above `Ω_{v(1)}`: `VSmallF` (`vs`) excludes exactly this.
- **With the carried fields there is no failure, standard or not**: on the 1,881 non-standard matrices with every
  carried field among the mutations (`../nonstd_t1.json`, `../nonstd_bad2.json`, `../nonstd_leaf2.json`,
  `../nonstd_aus.json`), `adsx` 1,397 instances, `aus` 524, `tplosx` 3,145, 0 failures; on the 12,074 such matrices
  among the mutations of 200 of them (`../gen2.json`), 13,222, 5,852, 24,559, 0 failures; on the 1,778 such
  matrices `S ++ [x]` (`../lastcol.json`), 281, 34, 884, 0 failures. The searches found no
  failure on the other non-standard matrices either (numbers in the parent); the bad-shape disjunct is used there
  too (`../nonstd_bad2.json`: mutations of 60 standard bad-shape matrices of `graftQ1`, 2,302 non-standard
  matrices, `adsx` 4,732 instances of which 2,125 by the disjunct, `tplosx` 7,146 of which 4,250), and for `aus`:
  `../nonstd_aus.json`, mutations of 60 matrices of `graftU` whose `aus` instances need the value of the seed,
  10,503 non-standard instances, 3,349 of them need the value of the seed, 0 failures.
- **Idea for a proof at the step** (not verified; only the case `W = Ω_{μ+1}`, `t = ψ_μ(c)`, was thought
  through): `VSmallF` of `M` bounds the component `c` of `v(m)` by `Ω_{v(m)}` or by a state; the seed `ψ_μ(σ)` is in
  standard form (`Good3` of `M.take x`), so the components of `σ` at the level `μ` are below `σ`; if
  `Ω_{v(m)}` occurs in the argument of `o_{M.take x}(c_1)` for the child `c_1` of `r` on the path, that argument
  is such a component, and `c ≤ Ω_{v(m)} < σ` gives `t < seed`. The work is the chain of frames from `r` down to
  `m`. This uses `Inv3V3` of `M` and of `M.take x`, which a step has (`StepCtx3`).
- The last step of that idea is proved and its premise is measured. `lt_seed_of_dom`, `lt_fsD_hole_of_dom`
  (`V3AFrTerm.lean`): a single term `ψ_a(c)` below `Ω_{μ+1}` is below the seed `ψ_μ(σ)` (in standard form) if
  `a < μ`, or `a = μ` and `c` is at most a component of `σ` at the level `μ`. On the instances of `adsx` and `aus`
  with `W = Ω_{μ+1}` (`../cap3000_dom.json`, 3,000 matrices from each of the 79 sets): `adsx` 9,868 instances, 7,887
  with `a < μ` and 1,981 with `a = μ` and such a component; `aus` 1,033, 731 and 302. No instance without one.
- `seedGeE_of_ctx`, `qn_carrierV3_of_inputs` (`V3AFrStep.lean`), `qn_carrierV3_of_inputsL` (`V3AFrTP1L.lean`): the
  seed bound, and the consumer in the form that takes the three fields as inputs of the step (together with
  `TP1LeafS`, see `frame-leaf`).
- **The part that is a fact about terms is proved** (`lt_fsD_of_lt_om`, `absUS_of_H`, `absDSX_of_H`): if
  `W = ψ_a(b)` with `b ≠ 0` and the summand is below `Ω_a`, then it is below `fsD(W, η)` for every `η`. In
  `../cap40000_live.json` this settles 593,027 of the 851,756 instances of `adsx` and 131,304 of the 139,923 of
  `aus`. Left for `AbsDSXH`: 258,729 instances (`W = Ω_a` 215,735; the summand has the subscript `a` 27,642; the
  bad-shape disjunct 15,352). Left for `AbsUSH`: 8,619 (`W = Ω_a` 5,878; same subscript 2,741).
- **False form: the seed replaced by `A₀ = fsD(o(r), 0)`** (`o(r)` with its hole filled by `0`, again a value of `N`
  only). `A₀` is not below the seed: it is above it in 43,141 of the 69,137 frames of `../cap3000_a0.json` (equal in
  14,492, below in 11,504). Smallest case `(0,0,0)(1,1,1)(2,1,0)(3,1,0)`: column 2 upgrades to column 1 in `N` and
  not in `N.take x`, so `v(2)` drops from `ω` to `1` and the seed is `ψ_0(ψ_ω(Ω_1))`, below
  `A₀ = fsD(ψ_0(ψ_ω(ψ_ω(Ω_1))), 0)`. The fields at the index `A₀` fail too: `adsx` in 105 of 112,472 instances,
  `tplosx` in 210 of 244,221 (smallest 34 columns); `aus` in none of 21,535. So the fields depend on the value of
  the seed itself.
- **The case `W = Ω_{μ+1}` at a step, reduced to a domination of components** (`V3AFrHole.lean`, green).
  `seed_form_of_ctx`: at a step (`StepCtx3`) the seed is `ψ_μ(σ)` in standard form. `absUS_hole_of_dom`,
  `absDSX_hole_of_dom`: the conclusions of `AbsUS`, `AbsDSX` at the calls `i` whose absorbing term is the hole
  `Ω_{μ+1}`, from `HoleDomU`, `HoleDomB`: for such a call and a summand `ψ_μ(c)` of `v(P_1 i)`, the argument `c` is
  at most a component of `σ` at the level `μ`. Measured (`../cap6000_hole.json`, 6,000 matrices from each of the 79
  sets): `HoleDomB` 3,616 instances, `HoleDomU` 527, 0 failures. Without the restriction to these calls the premise
  is false: 8,411 of 100,343 instances; smallest
  `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(2,1,1)(2,1,0)(3,2,1)(4,2,1)(5,0,0)(6,1,0)(7,1,0)(8,1,0)`, `i = 7`.
  `HoleDomU`, `HoleDomB` are not proved; they are statements about where the summands of `v(P_1 i)` occur in the
  argument of the seed.
