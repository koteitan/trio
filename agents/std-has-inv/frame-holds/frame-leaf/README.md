[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# frame-leaf

the limit leaves of a cut satisfy `s < fsD(k, η)` at every standard matrix (`HFrameLeaf`)

Status: 🚨 open

## Lemma

Since 2026-11-17 the statement in the top theorems is `TP1LeafS M ρ rk` (`WfExQ2.lean`, namespace `Ytosk.AFr`), at a matrix `M` with `Inv3V3` of `M` and of its prefixes (the new `HFrameV3`, `../README.md`): the same leaf condition, asked only at the frames `(i, c)` with `i` and `c` depending on the last column `x` in the step `t = 1`, `q ≠ r`, with the seed `o_{M.take x}(r)` in place of `ψ_{holeLev y}(1)`. It follows from the sum-prefix shape too (`tp1LeafS_of_pfx`). The former statement `TP1LeafG` (at every frame of every standard matrix) follows.

For every standard `N` (`≠ SRO`, `≠ []`) and every `σ`, `rk` with `Cons N σ`, `Rk N rk`, `Good3 N σ`: `TP1LeafG N σ`.

`TP1LeafG N σ`: take a frame `(i, c)` of `N` (`c` a counted child of `i`, `B` the state before `c`,
`o(c) = ψ_s(y)`) that rewrites (`B ≠ 0`, `B < y`, `Ω_{v(i)} < ψ_s(y)`), with no summand of `y` below `Ω_{s+1}` and
`OHole y`. For every leaf pair `CPairG s B y s k` (a position on the last-summand path where `y` has `Ω_k` and `B`
has `Ω_s`) with `k` a limit, `OHole k`, `s < k`: `s < fsD(k, ψ_{holeLev y}(1))`.

`hFrameLeaf_of_pfx` (`V3AFrSplit.lean`) proves it from the shape form `HFrameLeafPfx`: at every such leaf pair,
`s` is a sum-prefix of `k` (`∃ t, k = s + t`, Lean `k = app s t`).

Lean: `HFrameLeaf`, `TP1LeafPfx`, `HFrameLeafPfx`, `tp1LeafG_of_pfx`, `hFrameLeaf_of_pfx`, `lt_fsD_app`
(`V3AFrSplit.lean`), `TP1LeafG`, `CPairG`, `tp1C_of_ph3cG` (`V3TP1CutG.lean`), `TP1S`, `t1_main_vlocSX3S`
(`V3AFrTP1S.lean`), `TP1LeafS`, `t1_main_vlocSX3L`, `tp1LeafS_of_pfx` (`V3AFrTP1L.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Use: `tp1C_of_ph3cG` turns `PH3cG` and `TP1LeafG` into the field `tp1` (`TP1C`) of `Inv3V3`. That field is read
  by one theorem, `V3Main.qn_carrierV3`, and inside `WfQnA18.t1_main_vlocSX3` only through `WfQnH3.hW_of_TP1_0`:
  at the frames `(i, c)` of the expanded matrix `M` with `i < x`, `i` and `c` in `D` (`t = 1`, `q ≠ r`). The
  statement here asks it at every frame of every standard matrix.
- **Reduction to a shape** (proved): `tp1LeafG_of_pfx`. If `k = s + t` then `t ≠ 0` (as `s < k`), `t` has the hole
  of `k`, `fsD(k, η) = s + fsD(t, η)` (`fsD_app`) and `fsD(t, η) ≠ 0` for `η ≠ 0` (`fsD_ne_z_oh`), so
  `s < fsD(k, η)` for every `η ≠ 0` (`lt_fsD_app`). The index `ψ_{holeLev y}(1)` plays no role.
- Measured on every matrix of the 79 sets below 100 MB (`../leaf_full_small.json`, 5,142,114 matrices below SRO):
  1,984 leaf pairs in 1,363 matrices; 0 failures of `TP1LeafG`; in all 1,984 `s` is a sum-prefix of `k` (0
  exceptions to `TP1LeafPfx`); in 1,954 `s < fsD(k, 0)`, in the other 30 `s < fsD(k, 1)`. On the seven sets above
  100 MB (`../leaf_big_cap300000.json`: all of `graftA3`, `graftQ3`, 300,000 random matrices from each of `expPt2`,
  `ext2`, `ext2n2`, `std_b`, `t2ext`; 1,974,273 matrices): 250 leaf pairs, all with the sum-prefix shape. In the sample
  `../cap40000_live.json` (1,415,678 matrices) 377 of the 625 pairs are at frames `(i, c)` with `i`, `c` in `D` of a
  last column of type `t = 1`, `q ≠ r`: the place where the consumer uses `TP1C`.
- Smallest instance (20 columns; `python3 ../dump.py` on the matrix below): `i = 0`, `c = 4`, `B = Ω_{Ω_s}`,
  `y = Ω_{Ω_k}`, `s = v(4) = ψ_0(ψ_1(ψ_0(1)) + ψ_1(1))`, `k = s + ψ_0(Ω_1)`. `Ω_s` in `B` is `o(3)` (through
  `v(1) = ω^{o(3)}`): column 3 upgrades to `c = 4`, so `v(3) = v(4)`. `k = v(15) = v(16)`: `P_1(16) = 12`, column
  12 upgrades to 4, so `v(12) = s`, and `v(16) = v(12) + bumpW(16)` with no absorption. So here `s` is a
  sum-prefix of `k` because `Ω_k` comes from a row-1 descendant of a column with the value `v(c)`, and its bump
  term is not larger than the last summand of `s`.
  `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,0)(5,0,0)(6,0,0)(4,1,0)(5,0,0)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,0,0)(6,1,0)`
- If `s` is not a sum-prefix of `k`, then `k = s_0 + W`, `s = s_0 + t + …` with `t < W`: a summand of `s` was
  absorbed, and `s < fsD(k, η)` becomes `t < fsD(W, η)`, a condition of the same kind as `AbsDSX` (`frame-qn`),
  but at the index `ψ_μ(1)` instead of the seed.
- Where `Ω_k` comes from (`../probe_leaflink.py`, `../leaflink.log`; all matrices of `cbadext`, `graftR`, `lift1`,
  `graftM36x`, `graftA2`; 305 leaf pairs at frames of `D`): `k` is always the value `v(d)` of a `v` call `d` of `D`.
  In 218 pairs some such `d` has `v(P_1 d) = s`, so `k = v(d)` is `s` plus the last term of `d` (its bump term, or
  the last summand of the value it upgrades to), and the leaf condition at the seed is the absorption condition
  `AbsDSX` or `AbsUS` at `d`. In the other 87 pairs no such `d` has `v(P_1 d) = s`.
- **It needs that `N` itself is standard.** `TP1LeafG` is false on the 21-column matrix `N₁` =
  `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(4,2,0)(5,3,1)(6,3,1)(7,3,0)(5,3,1)(6,3,1)(7,1,0)`:
  frame `i = 8`, `c = 12`, `s = ψ_0(2) = ω^2`, `k = Ω_1`, `η = ψ_0(1) = ω`, `fsD(k, η) = ω ≤ s` (the absorbed
  case: `k = v(18) = v(14) + bumpW(18)`, `v(14) = v(12) = ω^2` as column 14 upgrades to 12, and `bumpW(18) = Ω_1`
  absorbs `ω^2`). `N₁` is not standard (`bms -s`); it has every structural
  field of `SInv`, `SInvX` and every carried value field of `Inv3V3` (`cons`, `good`, `rank`, `vs`, `fc`, `fo`,
  `kd`, `td`, `ph`, `fc3`, `rootS`, `rootP`; `vra` has no instance); every proper prefix of `N₁` is standard. The
  frame is in `D` of the last column (`t = 1`, `q ≠ r`). Checked with `tmp/wf/WfInvX/audit.py` and
  `tools/probe_leafg.py`; found by `../probe_nonstd.py` (`../nonstd_leaf2.json`: mutations of 50 standard matrices
  of `cbadext` with leaf pairs; on the 523 non-standard matrices with all carried fields, 671 leaf pairs, 10
  failures of `TP1LeafG`, 360 pairs where `s` is not a sum-prefix of `k`). So `TP1LeafG N` does not follow from
  `Inv3V3` of `N` without its frame fields, nor from the prefixes of `N` being standard. A proof has to use how
  the last column of `N` arose (the expansion or the drop that produced `N`).
- All matrices up to 8 columns with the structural fields and `Good3` (standard or not) have no leaf pair
  (`../struct8.json`); the failures there are on matrices without `Good3` (550 pairs, 38 failures).
- **The consumer does not need this lemma's index.** `WfQnA18.t1_main_vlocSX3` uses `TP1C` only to get
  `B < fsD(y, gamS μ b_r seed m)` for every `m`, by monotonicity from the index `ψ_μ(1) ≤ seed`.
  - `t1_main_vlocSX3S` (`V3AFrTP1S.lean`, green) is the same theorem with the hypothesis `B < fsD(y, seed)` at the
    frames `(i, c)`, `i < x`, `i` and `c` in `D` (`TP1S`).
  - `t1_main_vlocSX3L` (`V3AFrTP1L.lean`, green) derives that hypothesis from `PH3cG` (a carried field) and the
    limit leaves at the seed at those frames (`TP1LeafS`: `s < fsD(k, seed)`), as `tp1C_of_ph3cG` does for the
    index `ψ_μ(1)`; the successor leaves are below `ψ_μ(1) ≤ seed` (`seed_ge_one`).
  - `tp1LeafS_of_pfx`, `tp1LeafS_of_pfx_ctx`: the shape form gives `TP1LeafS` (the seed is not `0`).
  - Measured (`../cap6000_seed.json`, 352,923 matrices): `TP1S` 735,222 instances, `TP1LeafS` 124 instances, 0
    failures. On the non-standard matrices with every carried field (see the parent; 15,733
    matrices): `TP1S` 21,894 instances, `TP1LeafS` 1,425, 0 failures, while `TP1LeafG` fails there 45 times (in
    5,642 leaf pairs). Both need carried fields:
    `TP1S` is false on a 12-column matrix where only `ph` fails (`N₃` in the parent), and both fail on matrices
    without `Good3` (180 instances each, `../nonstd_bad2.json`). `TP1LeafS` had no failure on the non-standard
    matrices with `Good3` (565 instances). On `N₁` both hold (3 instances and 1 instance) although `TP1LeafG` and `TP1C` fail: with the seed
    as index the leaf condition is `ω^2 < fsD(Ω_1, seed) = seed`, which is the instance `i = 18` of `AbsDSX`.
- A proof in the present form may use only `Std N`, `Cons`, `Rk`, `Good3` (see the parent). Route: do not prove
  this lemma; remove `tp1` from `Inv3V3` and give the step `t = 1`, `q ≠ r` the input `TP1LeafS` (parent, "Route").
