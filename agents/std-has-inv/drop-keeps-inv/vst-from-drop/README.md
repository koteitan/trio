[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# vst-from-drop

the input `vst` (`VSmallNew`) follows from the drop conclusion at the child and `VSmallF` of `M`

Status: ✅ proved

## Lemma

Let `x` be the last column of `M`, `i < x`, and let `cs` be the last counted child of `i` in `M.take x` with `v′(cs) ≠ v(cs)`. Let `B` be the state of the frame of `i` before `cs`. If `PV2` holds at `cs` (the drop conclusion for `v(cs)`), `v(i)` is standard, and every component `g` of `v(cs)` at the level `v(i)` satisfies `g ≤ Ω_{v(cs)}` or `g ≤ B` (`VSmallF M ρ` at this frame), then every component `g` of `v′(cs)` at the level `v(i)` satisfies `g ≤ Ω_{v′(cs)}` or `g ≤ B`.

So `VSmallNew M x ρ ρ′` follows from `PV2` at every column before `x` and `VSmallF M ρ`, and the induction of the drop lemma does not need `VSmallNew` as a hypothesis.

Lean: `comps_small_of_lhd`, `vsmallNew_at`, `vsmallNew_of_drop`, `po_of_hardI`, `drop_all_hardWI`, `drop_all_hardWIB` (`V3ADrDrop.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Term lemma `comps_small_of_lhd`: if `v′ ◁ v`, `v′` is standard, and every component of `v` at the level `a` is at most `Ω_v` or at most `B`, then every component of `v′` at the level `a` is at most `Ω_{v′}` or at most `B`.
- Proof of the term lemma: descent on the size of a bad component `g = ψ_e(b) + c` (`g > Ω_{v′}` and `g > B`).
  - `g > Ω_{v′}` gives `v′ ≤ e`, and `e ≠ v′` because `e` is a proper subterm of `g`, which is a proper subterm of `v′`. So `v′ < e`.
  - If `e ≤ v`: the definition of `◁` with `c = e` gives a component `d` of `e` at the level `a` with `g ≤ d`. Then `a ≤ e` (otherwise `v′ < a` and `v′` has no component at the level `a`), so `d` is a component of `g`, hence of `v′`, and it is bad and smaller than `g`.
  - If `v < e`: the definition of `◁` with `c = v` gives a component `d` of `v` with `g ≤ d`. `d ≤ Ω_v < g` and `d ≤ B < g` are both impossible.
- The weak case of `PV2` (`v′` is not `⊴ v`): `PV2` contains `WCSP2`, which gives `WCS2 (v(i)) (v′(cs))` because `i = P_0(cs)`. At the level `u = v(i)` the term `v(i)` has no component (`comps_self_nil`), so `WCS2` gives `g ≤ Ω_{v′(cs)}` directly.
- In the induction of the drop lemma the fact is used in the `o` step at `i`, where `PV2` at the counted child `cs` is known (`po_of_hardI`). After the induction `VSmallNew` itself follows (`vsmallNew_of_drop`); this is the field `vst` of `DropInputsV3` and the second part of `DropV3`.
- Measured before the proof (`probe_vst.py`; random samples of at most 4,000 matrices of the sets Cprime, d3s, std_a, graftE, t0ext; 24,664 instances, 0 failures). Why `v(cs)` changes: `x − 1` loses its upgrade 4,262 (then `v′(cs) ≤ v(i)` and there is no component), `cs` upgrades to a column whose `v` changes 4,749, `cs` has row 2 nonzero and its bump term changes 15,653. The new value is `⊴` the old one in 22,768 instances and weak in 1,896. The bound `B` is needed in 6 instances.
- The same descent may apply to other conditions of the type "the components of a new subscript are small" (`VSmallNewN` of `t = 0`, `VSmallNewR`), when the new subscript is `◁` the old one. This is not checked.
