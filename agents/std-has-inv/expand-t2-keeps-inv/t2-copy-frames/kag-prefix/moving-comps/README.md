[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# moving-comps

the components at the moving positions of `s − a` are dominated (`KG3`)

Status: 🚨 open

## Lemma

At a copy frame `(a, Lv, cv)` and a level `u` (as supplied by `T2VRAK`), if `cv = ψ_s(y)` and `V < s`:

- if `a ≤ s`: every `g ∈ compsAN V u n (s − a)` satisfies `g ≤ Ω_s`, or `g ≤ spArg(a, 0, ΣLv)`, or `g ≤ d` for some `d ∈ compsAN V u m (a − V)`,
- otherwise: the same for every `g ∈ compsAN V u n (s − V)`.

`compsAN V u n t` are the components of `t` at the level `u` that sit under subscripts `> V` only (the positions that `σ` moves). `s = v_P(c)` for the counted child `c` of `i`, and `a = v_P(i)`.

Lean: `KG3`, `kG2_of_kG3`, `kG3_of_kG2`, `compsAN_add` (`V3ACpVKG.lean`, namespace `Ytosk.ACpV`). In the form of the top theorem: `T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => KG3 V a Lv cv u) M)`.

## Tree

No children. This lemma is a leaf.

## Points

- On the sibling-duplication family (2026-11-20; `agents/std-has-inv/make_sibdup_family.py`, 196,645 standard matrices; `run_kg3_pkl.py`, log `kg3_sibdup.log`): 1,636 frames with `s < a`, every moving component in one of the alternatives (21,481 at `Ω_s`): 0 failures.
- **A hypothesis of the top theorems since 2026-11-19** (`translation_order_res38`, `translation_surj_res48`, `V3TopKA.lean`: `T2VRAK KG3` in place of `T2VRAK KAG2P`; see [kag-prefix](../README.md)). Measured on the `t = 2` extension sets (`run_kg3_pkl.py`, which runs `probe_kg3.py` on one pickle): 0 failures on `tmp/claude/ext1x_t2.pkl` (225,514 matrices; 34,979 moving components of `s − a`; `kg3_ext1x_t2.log`) and on `tmp/claude/expP_t2_C.pkl` (92,388; 388,002; `kg3_expP_t2_C.log`). There every one is `≤ Ω_s` or literally a moving component of `a − V`; the alternative `≤` the state is never needed. The same on the whole `tmp/claude/expP_t2.pkl` (2,460,115 matrices; 2,054,961 moving components; `kg3_expP_t2.log`).
- It gives the second field `KG2` of `KAG2P` (`kG2_of_kG3`, green), and `KG2` gives it (`kG3_of_kG2`): it is the second field restricted, for `a ≤ s`, to the moving components of `s − a`. It is not proved.
- The reduction is a statement about terms: for standard `V ≤ a ≤ s`, `s − V = (a − V) + (s − a)` (`add_sub_cancel'`, `sub_add_dist`), and a moving component of a sum is a moving component of one of the two terms (`compsAN_add`). A moving component of `a − V` is the third alternative with `d = g`.
- Since `KG3` is a restriction of `KG2`, the old measurement of `KAG2` covers it: 0 failures on the 86 sets (`tmp/claude/kag2_20261106.log`, `tmp/claude/t2vrak86_20261106.log`, 2026-11-06).
- Measured on 15 sets, 1,500 matrices each (`../probe_ka.py`, `../probe_ka_cap.log`), per moving component `g` of `s − V`: 3,256 are literally moving components of `a − V`; 7,231 are `≤ Ω_s`; 134 need `≤ spArg(a, 0, ΣLv)`. The third alternative is never needed with `g ≠ d`.
- Every frame with a moving component that is not one of `a − V` has `P_1(c) = i`, row 2 of `c` equal to 1 and no upgrade at `c`. Then `s = a + W` and `s − a = W = ω^(1 + bump terms of c)`. So the open part is about the moving components of `W`, the bump summand of the child `c`: with `W = ψ_w(y′)`, they are `y′`, its moving components and those of `w − V`. `w` is the `v` of a child of a bump child of `c`, and the high part of `y′` comes from the argument of the `o` of that column.
- At the frames that the user reads (`cv = ψ_s(y)`, `V < s`, the trigger, a nonzero high part of `y`), the user `qVRAshK_KVRA3` also has `QVRAt a Lv cv u`, the statement of `VSmallRAll` of `P = M[n − 1]` at this frame and level: every component `g` of `s` at `u` is `≤ Ω_s`, `≤ spArg(a, 0, ΣLv)`, or below a component `d` of `a` at `u`. The moving components of `s − a` are components of `s`. So at those frames the first two alternatives of `KG3` are free, and its content is only this: when a moving component of `s − a` is above `Ω_s` and above the state, the `d` can be taken at a moving position of `a − V`. The type of `hAGP` asks `KG3` at every copy frame, also where the user does not read it.
- Measured (`../../v-dom/probe_trig.py`, `../../v-dom/probe_trig_cap.log`, 16 sets, 1,500 matrices each; 20,055 pairs (frame, level) that the user reads and 30,989 that it does not): a moving component of `s − a` that is not a moving component of `a − V` is `≤ Ω_s` (1,196 read, 8,575 unread) or `≤` the state (125 read, 9 unread). The third alternative was never needed for it.
- By position (`probe_kg3.py`, `probe_kg3_cap.log`, 16 sets, 1,500 matrices each). Write `s − a = ψ_w(Y) + c′`. A moving component is `Y`, a moving component of `Y`, or a moving component of `w − V`; none came from `c′`. The first alternative that holds, counted per component:

  | `w` against `a` | position | literally in `a − V` | `≤ Ω_s` | `≤` the state |
  |---|---|---|---|---|
  | `w = a` | `Y` | 27 | 1,318 | 90 |
  | `w = a` | in `Y` | 438 | 2,485 | 44 |
  | `w = a` | in `w − V` | 564 | 0 | 0 |
  | `w < a` | `Y` | 194 | 63 | 0 |
  | `w < a` | in `Y` | 64 | 48 | 0 |
  | `w < a` | in `w − V` | 32 | 0 | 0 |
  | `w > a` | `Y` | 88 | 5,017 | 0 |
  | `w > a` | in `w − V` | 188 | 1,577 | 0 |

  For `w = a` the components of `w − V` are those of `a − V` by definition. The state is needed only for `w = a`, for `Y` and its moving components: `Y` is the argument of the bump summand `ω^X` of `c`; `w` is the `v` of a child of a bump child of `c` (`bumpX_index`, `V3VAncPos.lean`), and `w = a` says that this column has the same `v` as `i`. In 437 pairs (frame, level) `s < a`.
- A route that is not tried: derive `s = add a W` from `Cons P` (the equation `vRhs` at `c`), so that the residual speaks of `W` in terms of the matrix; for `W = 1` there is no moving component.
- An earlier form without the third alternative (`KAG`) is false: 2,643 failures on the grafted sets (`tmp/claude/measure_kag2.py`, `V3T2VRAK2.lean`).
- **New C2 matrices (2026-12-11; `kg3_ext1c2.log`).** `run_kg3_pkl.py` on the 7,193 C2 matrices of `ext1_c2_prefix.json` and `ext1_c2_gen2.json` of `agents/std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/c2-q-frame/c2-chain-path`: no `FAIL` (291 moving components, all `≤ Ω_s`; 9,648 frames with `s < a`).
