[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# esc-with-vra

the same statement with `VSmallRAll` of `M[n − 1]` as a hypothesis, and `u ≤ V` only at guarded columns (`T2VRACopyEsc3`)

Status: 🚨 open

## Lemma

As [vra-copy-esc](../README.md), with two changes. `P = M[n − 1]` also satisfies `VSmallRAll`. The conclusion is: `u` is a level of `i` in `P`, and if `i` is guarded (a descendant of `r` in row 1 in `P`) then `u ≤ v_P(r)`.

Lean: `T2VRACopyEsc3`, `t2VRACopyEsc3_of_2`, `vsmallRAll_expand_t2V3U3` (`V3ACpFCopyEsc3.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- It is weaker than `T2VRACopyEsc2` (`t2VRACopyEsc3_of_2`) and it is what the user reads (`vsmallRAll_expand_t2V3U3`, a copy of `vsmallRAll_expand_t2V3U2`): the induction on `n` has `VSmallRAll P`, and `copyFrame_VRA` asks `u ≤ V` only at the guarded columns.
- Measured: the premise never holds (see the parent: 1,107,221 components, none escapes), so there are 0 failures and 0 cases.
- Equivalent form, by contraposition: at a copy frame of `N` and a level `u` of `N` that is not a level of the source column in `P` (or, at a guarded column, is above `V`), `QVRAt` holds. With `VSmallRAll P` the following cases of the table of the parent are immediate or remain:
  - unguarded column, `u` a level of `i` in `P`: nothing to prove (the conclusion holds);
  - guarded column, `u ≤ V` a level of `i` in `P`: nothing to prove;
  - guarded column, `u = f(u′) > V` (class A): `QVRAt` of `N` at `f(u′)` has to come from `QVRAt` of `P` at `u′`. In the sample every component there is the image under `sh` of a component of the source subscript at `u′`. This needs a term lemma for the transport at the levels above `V` (the existing transport `QVRAshK` is for `u ≤ V`; for `FrameDom` the corresponding lemma is `frameDom_copy_high_component`);
  - unguarded column, `u = f(u′)` not a level of `i` in `P` (class A): the frame is unchanged, the level moved.
- A proof also needs the correspondence of the levels: every level of `i + L` in `N` is a level of `i` in `P` or `f(u′)` for a level `u′ ≥ V` of `i` in `P` (0 exceptions in the sample). The path of `i + L` in `N` passes through `r + L`, then through the seed columns `q = P_0(x)`, …, `r`.
- No proof was attempted.
