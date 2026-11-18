[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t2-copy-frames

the frames of the copies in `M[n]` satisfy the component conditions

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

At a step of type `t = 2`, the conditions on the components at the frames of `N = M[n]` that give `VSmallRAll N` and `FrameClosed N`. Six residuals remain; they are the children below.

Lean: `t2VRAV2_of`, `T2VRAK` (`V3T2VRA.lean`), `qVRAshK_KVRA` (`V3T2VRAK.lean`), `comps_sh_low`

## Tree

- 🟡 [fd-shift](fd-shift/README.md) — `FrameDom` is preserved by the shift at each real copy frame (`FDshAt`)
- ✅ [vra-qn-dom](vra-qn-dom/README.md) — case qn: the components of `s′ = v_N(q)` at the levels of `r`, in the form of the repaired `vra` (`T2VRAQNDomN`)
- 🟡 [vra-seed-c](vra-seed-c/README.md) — case C: the frames of `r` in `M[n]` satisfy the condition of `VSmallRAll` (`T2VRASeedC`)
- 🟡 [vra-copy-esc](vra-copy-esc/README.md) — a component of a copy frame that escapes the three bounds lies at a level of the source column (`T2VRACopyEsc2`)
- ✅ [v-dom](v-dom/README.md) — the hypothesis `hVD` is not needed: the components of `V′` that occur in `f(s)` are bounded by `VDomF`, the first field of `FDInW` (2026-11-19)
- 🟡 [kag-prefix](kag-prefix/README.md) — the components of `s − V` at the moving positions are dominated at each copy frame (`KG2`, from `KG3`); the first field of `KAG2P` is not needed (2026-11-19)

## Points

- Skeleton (`t2VRAV2_of`): `VSmallRAll` of `N` follows from the transport of the frame condition by the shift, the frames of the seed column, the levels of the prefix (which are levels of `M`) and the levels of the copies.
- The shift sends a component at a level `u ≤ V` to an original component, to its image under the shift, or to a component of `V′` (`comps_sh_low`). Therefore the levels matter only up to `V` and on the path; conditions asked at all levels were false.
- Statements about terms alone, without the matrix, were false here three times: `FDsh`, the prefix form of `VDomU`, and the first field of `KAG2`. The counterexamples have term size 8–9, where absorption in sums happens; enumeration up to size 6 showed nothing.
- The copy frames are the frames `(a, Lv, cv)` of a copy column: `a` is the `v` of the column, `Lv` the values of the earlier counted children, `cv` the value of the current counted child (`T2CopyK`, `T2VRAK`).
