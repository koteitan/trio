[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# hard-gap

in a rewriting frame whose child lowers its high part, the components of the new argument above the old child are at most the new state (`HHardGap`)

Status: 🚨 open

## Lemma

Let `M` be standard (`≠ SRO`, length `≥ 2`) with `Inv3V3 M ρ rk`, `x` its last column, `ρ′` the canonical valuation of `M.take x`. Let `i < x`, let `cs` be the last counted child of `i` in `M.take x`, and let `B` be the state of the frame of `i` before `cs`. Assume

- `v′(i) = v(i)`; write `a = v(i)`,
- `o′(cs) = ψ_s(y′)` and `o(cs) = ψ_s(y)` with the same subscript `s > a`,
- both children rewrite the state: `B < y′`, `B < y`, `Ω_a < ψ_s(y′)`, `Ω_a < ψ_s(y)`,
- the high part of `y′` is below the high part of `y` (the high part of an argument is its part at or above `Ω_{s+1}`),
- the drop conclusion `PO`, `PV2` holds at `cs` and at every column `c < x` whose `o` call has a smaller rank than the `o` call of `i`.

Let `g` be a component of `y′` at the level `a` such that

- `g` is not a component of `y′` at the level `s`,
- `ψ_s(y) < g` and `B < g`,
- the head subscript of `g` is above `s`,
- `g ≤ H s y`.

Then `g ≤ H s y′`.

`hardArgI_of_gap` and `hardArg_of_I` give the input `hard` (`HardArg`) from this.

Lean: `HHardGap`, `HardGapI`, `HardArgI`, `hard_descent`, `hard_descent2`, `hardArgI_of_gap`, `hardArg_of_I`, `po_of_hardI` (`V3ADrDrop.lean`), `HardArg`, `node_ot_hard` (`V3DropStrong.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Where it is used: once, in the `o` step of the drop lemma at `i` (`po_of_hardI`), through `node_ot_hard`. It gives that the new value `o′(i) = ψ_a(H s y′)` is standard. In the other cases of that step (the high parts are equal, or `a = s`, or one side does not rewrite) the `⊴` relation of the child suffices.
- What is proved (`V3ADrDrop.lean`). The input `HardArg` asks `g ≤ H s y′` for every component `g` of `y′` at the level `a`.
  - The inductive form `HardArgI`: the induction of the drop lemma supplies `v′(i) = v(i)` and the drop conclusion at every call of smaller rank; after the induction `HardArg` is recovered (`hardArg_of_I`).
  - `hard_descent`: descent on the size of a bad component `g` (`g > H s y′`), from `ψ_s(y′) ◁ ψ_s(y)` (`PO` at `cs`). If `g ≤ ψ_s(y)`, the definition of `◁` with `c = g` gives a component of `g` that is bad and smaller. If `g = ψ_s(β) + γ > ψ_s(y)`, then `β ≥ y > H s y′` is a bad component and smaller. A head subscript below `s` gives `g < ψ_s(y)`.
  - `hard_descent2`: a component of `y′` at the level `s` is below `y′ ≤ H s y′`, because `ψ_s(y′)` is standard. A component `g ≤ B` is below `y′`. The definition of `◁` with `c = ψ_s(y)` and `VSmallF M ρ` at `(i, cs)` give that a component above `ψ_s(y)` is at most `B`, or at most `y`, or at most a component of `y` at the level `a`; in the last two cases it is at most `H s y`, because the old value `ψ_a(H s y)` is standard (`FrameOT`).
- An open component is reached through a subterm `ψ_λ(β)` of `y′` with `a ≤ λ < s` (it is not a component at the level `s`), and it lies above `ψ_s(y)`, `B` and `H s y′`, and at most at `H s y`.
- Measured classes of the instances of `HardArg` (`probe_hard.py`; random samples of at most 4,000 matrices of the sets Cprime, d3s, std_a, graftE, t0ext; 23,757 instances, 0 failures):
  - In every instance every component of `y′` at the level `a` is at most the high part of `y′` (this is stronger than `≤ H s y′`).
  - The low part of `y′` is `0` in 23,002 instances.
  - The high part of `y′` is a proper prefix (as a list of summands) of the high part of `y` in 1,495 instances; in 22,262 the two differ inside a summand.
  - `x` lies three or more levels below `cs` in 20,226 instances. `cs = x − 1` never occurs. `B = 0` in 12,753.
- Measured gap (`probe_gap.py`; random samples of at most 1,000 matrices of each of the 79 sets below 100 MB; log `log_gap_cap1000.txt`; 120,237 instances of `HardArg`, 0 failures). The count is for the components that are not components at the level `s`, lie above `ψ_s(y)` and have a head subscript above `s`:
  - 82,909 instances have no such component. For them the lemma is proved.
  - 37,328 instances have 102,054 such components. Of these 63,658 are at most `B` (excluded by the premise `B < g`), 3,078 are components of the common prefix `P` of the two high parts, 844 are not components of `P` but at most `P`, and 34,474 are only at most the high part of `y′`.
  - Of the 98,976 components outside `P`, 42,278 are also components of `y` at the level `a`; the others are new terms.
- Where the open components sit (`probe_gap2.py`; random samples of at most 600 matrices of each of the 79 sets below 100 MB; log `log_gap2_cap600.txt`; 72,156 instances of `HardArg`). After all the reductions in Lean, 10,304 instances have an open component; there are 21,296 open components. The probe walks `y′` and `y` together: at each level the two lists of summands have a common prefix and then a summand that differs; if the two summands have the same subscript, it goes into their arguments. The walk ends at two summands with different subscripts in 8,648 instances, and at the end of the list of `y′` in 1,557.
  - 12,082 open components are components of the last differing summand of `y′`, where the subscripts differ. In 11,041 of them the walk ends at the top level, the new summand is `Ω_{e′}`, the component is a component of the new subscript `e′`, `e′ ⊴ e` for the old subscript `e`, and every component of `e` and of `e′` at the level `a` is at most `Ω_e` (`Ω_{e′}`) or at most `B`. For these, `comps_le_of_lhdE` gives `g ≤ H s y′` from the statement about the old subscript `e`. In a sample of 10 sets, `e′`, `e` are the values `v′(c_1)`, `v(c_1)` of the last counted child `c_1` of `cs` in 103 of 792 such components; in the others they belong to a deeper column, whose value reaches the state of `cs` through rewriting frames.
  - 887 open components are components of the last differing summand at a deeper level, where the old subscript does not have this property.
  - 1,046 are components of one of the common prefixes. 8,114 are elsewhere (for example in the common subscripts along the walk). 53 are after the last differing summand.
- Measured statement about the old values (`probe_oldup.py`; at most 1,000 matrices of each of the 79 sets; log `log_oldup_cap1000.txt`; 120,237 instances): in the frame `(i, cs)` of an instance, for every counted child `c` of `cs` in `M`, every component of `v(c)` at the level `a` is at most `Ω_{v(c)}` or at most `B` (134,349 pairs, 0 failures). When the last counted child `c_1` of `cs` in `M.take x` changes its subscript (6,078 instances): `y′ = B_cs + Ω_{v′(c_1)}` with `B_cs` the state of `cs` before `c_1`, `v′(c_1) ⊴ v(c_1)` in 5,767 and weak in 311, and `v′(c_1)` has the same property.
- The statement about the old subscripts as a statement about `M` alone (`probe_vsanc.py`; at most 1,000 matrices of each of the 79 sets; log `log_vsanc_cap1000.txt`). Let `(i, cs)` be a frame with `cs` a counted child of `i`, `a = v(i)`, `B` the state before `cs`, and `c` a column below `cs`. The statement is "every component of `v(c)` at the level `a` is at most `Ω_{v(c)}` or at most `B`".
  - It holds when `c` is a counted child of `cs`, the frame `(i, cs)` rewrites and `v(i) < v(cs)`: 271,344 triples, 0 failures. This contains the statement of the previous point.
  - False without "rewrites": 311 of 319,979. False without `v(i) < v(cs)`: 10,088 of 519,899; smallest counterexample `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,2,1)(8,2,0)(4,0,0)`, `(i, cs, c) = (7, 8, 12)`.
  - False for a column `c` deeper below `cs`, also along a chain of rewriting frames from `(i, cs)` down to the parent of `c` with `v(i) < v(cs)`: 8,729 of 392,837; smallest counterexample `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,2,1)(8,2,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(4,2,0)(5,3,1)(6,3,1)(7,2,0)(6,0,0)`, `(i, cs, c) = (0, 7, 12)`. For every ancestor frame without premises: 47,287 of 3,318,345.
  - With `cs = c` the statement is `VSmallF`: 1,572,729 cases, 0 failures.
- Example of an open component. `M = (0,0,0)(1,1,0)(2,2,0)(3,2,0)(3,0,0)(4,1,0)(5,2,0)(3,0,0)`, `i = 0`, `cs = 1`, `a = 0`, `s = 1`, `B = 0`: `y′ = ψ_2(Ω_2 + ψ_0(Ω_2))`, `y = ψ_2(Ω_2 + ψ_0(Ω_2) + 1)`. The open component is `Ω_2`, the argument of the unchanged value `o(4) = ψ_0(Ω_2)` of column 4, which has `v = 0 < s`. It sits in the common prefix of the arguments of the two differing summands, one level below the high parts. (`show_gap.py`)
- False: the term form with the relation at `cs` only (`bf_hard.py`). `a = 0`, `s = 1`, `y′ = Ω_v` with `v = ψ_0(Ω_{Ω_1})`, `y = Ω_{Ω_1}`: `ψ_1(y′)` and `ψ_1(y)` are standard, `ψ_1(y′) ◁ ψ_1(y)`, the old value `ψ_0(H 1 y)` is standard, the high parts are `y′ < y`, but the component `Ω_{Ω_1}` of `y′` (inside the subscript `v`) is above `H 1 y′ = y′`. In a matrix this is excluded by the drop conclusion at the grandchild: the subscript would change from `Ω_1` to `ψ_0(Ω_{Ω_1})`, which is neither `⊴` nor the weak alternative of `PV2`. So a proof needs the drop conclusion at the descendants of `cs`; this is why `HardGapI` carries it for every call of smaller rank.
- Route, not carried out. `y′` and `y` share their structure along the path of the changed children: at each level the two states have a common prefix of summands, then one summand that differs, either in its subscript or only in its argument, and in the second case the same holds one level deeper.
  - A component of a common prefix `P` at the top level is at most `P`: it is smaller in size than `P`, so it does not extend `P`; if it were above `P`, it would exceed `P` at some summand and so exceed `H s y` (`comps_lt_prefix` in `FS.lean` is this argument). The same argument one level deeper covers the example above: `g` in the prefix `X′` of the argument `X` with `g < ψ_e(X)` gives `g ≤ ψ_e(X′)`.
  - Open: the components that are new terms. They come from the changed subscripts `v′` of the descendants. On paper, when the first differing summands have different subscripts `e < e″`: the definition of `◁` with `c = ψ_s(P + Ω_{e+1})` gives, for a largest bad component `g`, that `g ≤ P + Ω_{e+1}` or that `g` is a component at the level `a` of the subscript `e`. For the old values a bound on such components is `VSmallRAll` (levels `PathLvAll`). For the new values it is not available; `comps_small_of_lhd` transfers such a bound from `v` to `v′ ◁ v`.
  - On paper, the largest class above (the two states differ at the top level in the summands `Ω_{e′}` and `ψ_e(b)` with `e′ < e`, common prefix `P`, and `g` is a component of `e′`) closes by the same descent, if `e′ ◁ e` is known. A bad `g` is at most `H s y` and above `P + Ω_{e′}`, so `g = P + g_2` with the head subscript `ε` of `g_2` in `(e′, e]` (`ε = e′` is excluded by the sizes). The definition of `◁` for `ψ_s(y′) ◁ ψ_s(y)` with `c = ψ_s(P + Ω_ε)` gives a smaller bad component (a component of `ε`), or `g = P + Ω_ε`; the components of `P` are below `P`, and those of `s` are excluded by `VSmallF`. For `g = P + Ω_ε`, the definition of `◁` for `e′ ◁ e` with `c = ε` gives a component of `ε` above `g`, which is a smaller bad component of `e′`. What is missing for this class is the identification of `e′`, `e` as `v′(c)`, `v(c)` of one column `c` (then `PV2` at `c` gives `e′ ⊴ e`); `c` is in general not a child of `cs`.
  - A proof along these lines is an induction along the path of the changed children that carries the upper levels `a`, like the levels `PathLvAll` of `VSmallRAll`.
- Probes: `probe_hard.py`, `probe_gap.py`, `bf_hard.py`, `show_hard.py`, `show_hard2.py`, `show_gap.py` in the parent directory.
