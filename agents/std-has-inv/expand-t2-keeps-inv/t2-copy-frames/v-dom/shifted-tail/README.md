[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# shifted-tail

the nested subscripts of `s − V` with a low head keep a prefix of `V′` inside the one kept by `f(a)` (`NestedKeepLow`)

Status: 🚨 open

## Lemma

At a copy frame where the bound of `v-dom` is read (`V < a`, `cv = ψ_s(y)`, `V < s`, the trigger after the shift, a nonzero high part; `VDomNested`): for every subscript `t` in `nestedSubs V n (s − V)` (the subscripts above `V` that `σ` meets in `s − V`, at any depth) whose `t − V` has its head at or below `V` (`¬ V < lev(t − V)`),

`keep(V′, σ(t − V))` is a prefix of `keep(V′, σ(a − V))`,

where `keep(V′, X)` is the prefix of the summands of `V′` that `add V′ X` keeps.

Lean: `NestedKeepLow`, `VDomNested`, `nestedSubs`, `nestedKeep_of_low`, `keep_sh_eq_z_of_moving_head`, `comps_sh_levA_keep`, `comps_sh_levA_nested_summand`, `qVRAshK_KVNested`, `t2_small_of_framesNested` (`V3VDomNested.lean`); in the top theorems `translation_order_res35`, `translation_surj_res45` (`V3TopNested.lean`) as `hVD : T2AtV3 (fun M _ => T2VRAK VDomNested M)`. The earlier form of this leaf: `VDomTailN` (`V3VDomTail.lean`).

## Tree

No children. This lemma is a leaf.

## Points

- **Restated on 2026-11-17 (codex task 13; checked here).** The components of the third case of `comps_sh_levA` are traced to the nested subscript `t` that introduced them and to a summand of `keep(V′, σ(t − V))` (`comps_sh_levA_keep`, `comps_sh_levA_nested_summand`); the other components are bounded by `QVRAt` and `KG` in the user. If the head of `t − V` is above `V`, `keep(V′, σ(t − V)) = 0` (`keep_sh_eq_z_of_moving_head`), so only the low nested subscripts are left. The copy engine `qVRAshK_KVNested` then closes with `d = g`, as for the kept prefix of `f(s)`.
- **No instance on the grafted family** (`../../../../probe_nestedkeep.py`, `nestedkeep_graft.log` in `agents/std-has-inv`): at the 39,246 frames with `V < a`, no nested subscript has its head at or below `V`. A proof that they do not occur closes `hVD` (codex task 14).
- **Why the premise is empty** (2026-11-18, measured on the grafted family; probes and logs in this directory). `nestedSubs V n X` enters a summand `ψ_{s′}(y′)` of `X` only when `V < s′`, so it is empty exactly when every summand of `X` has its subscript `≤ V`. At all 39,246 frames, `s − V` has no summand above `V`: there is no nested subscript at all (`probe_nested_src.py`, `nested_src_graft.log`). So `NestedKeepLow` would follow from `TailLow V s`: every summand of `s − V` has its subscript `≤ V`.
  - Which condition of the frame does it (`probe_tail_cond.py`, `tail_cond_graft.log`): with only `V < s`, 43,470 of 336,072 pairs `(i, c)` have a summand above `V`; with `V < a` too, 17,088 of 150,169; with the trigger in `P`, 0 of 40,367. At all 17,088 the argument of `o_P(c)` is `y = 0` (`probe_tail_why.py`): 13,191 where `c` has row 2 equal to 1 and `P_1(c) = i`, 3,897 where `c` upgrades. The trigger `B < y` excludes `y = 0`.
  - A column form (`probe_tail_col.py`, `tail_col_graft.log`): at every column `j ≥ r` of `P` with `V < v_P(j)` and `o_P(j) = ψ_{v_P(j)}(y)`, `y ≠ 0` (359,394 columns, guarded or not), every summand of `v_P(j) − V` has its subscript `≤ V`. The columns with a summand above `V` (57,930) all have `y = 0`. Where such a summand comes from: `W = ω^(1 + bump terms)` of a column with row 2 equal to 1 has the level of the `o` of the children of its bump child, and an upgrade copies a summand of `v(k)`.
  - It is not a fact about a row-1 ancestor in general (`probe_tail_std.py`, `tail_std_graft.log`): in the standard matrices of the family, for a column `i`, a strict row-1 ancestor `p` and a rewriting counted child `c` of `i` with `v(p) < v(c)`, 222,487 of 2,482,562 triples have a summand of `v(c) − v(p)` above `v(p)`. With `p = P_2(j)` for a column `j > c` it has 0 of 6,176 (`probe_tail_row2.py`), but at the copy frames `N` has no column `j > c` with `P_2(j) = r` (`probe_tail_j.py`). So the proof has to use that `V = v(r)` for the root `r = P_2(x)` of the step.
- **False for terms alone** (codex task 14; checked here; `V3NestedLowCex.lean`, axioms `propext`, `Quot.sound`): `V = 1`, `t = V′ = 2`, `s = ψ_2(0)`, `a = ψ_1(0)`, `y = ψ_{s+1}(0)`, `Lv = []` are standard, `t` is a nested subscript of `s − V` with `t − V = 1` (head at level `0 ≤ V`), every premise of `VDomNested` holds, and `keep(V′, σ(t − V)) = 2` is not a prefix of `keep(V′, σ(a − V)) = 0` (`not_vDomNested_term`). So the proof needs the matrix: a lemma that ties each nested subscript `t` of `s − V` (`s = v_P(c)` for the counted child `c` of the guarded column `i`) to the value of a column of the copy, from which `V < lev(t − V)` follows. `T2GuardVal` (values of the unguarded columns that a guarded column reads are `≤ V`) and `gv_gt` (a guarded value is `> V`) do not give it: `t = V + 1` satisfies `V < t` with a low head.
- The points below are about the earlier form `VDomTailN`.
- Where it comes from (2026-11-17, codex task 12; checked here): `VDomN` is proved except for these components. The case `a = V` is closed because `f(a) = V′` (`vDomN_self`). For `V < a`, the components of the kept prefix `keep(V′, σ(s − V))` are components of `f(a)`, because `a ≤ s` makes `f(a)` keep at least that prefix (`VDomP.retained_comps`). `VDomTailN` is weaker than `VDomN` (`vDomTailN_of_N`).
- Measured: the premise has no instance on the grafted family. At all 327,803 components with `a ≠ V` that the user reads, the component is in the kept prefix of `f(s)` (`../../../../probe_vdu_src.py`, `vdu_src_graft.log` in `agents/std-has-inv`).
- How such a component could arise in Lean: the third case of `comps_sh_levA` (`V3T2VRAK.lean`), a summand of `V′` met inside a nested subscript `f(t) = add V′ σ(t − V)` for a subscript `t > V` that occurs in `s − V`; or a component of `σ(s − V)` from the other two cases that is equal to a component of `V′`. Measured for the first kind (`../../../../probe_vdu_shape.py`, `vdu_shape_graft.log`): at all 39,246 frames with `V < a`, for every such `t` the prefix of `V′` kept in `f(t)` is a prefix of the one kept in `f(a)`; and `s` starts with `a` (the summands of `a` are a prefix of those of `s`) at 39,183 of them.
- A route: refine the third case of `comps_sh_levA` so that it names the nested subscript `t` and the summand `q` of `keep(V′, σ(t − V))`, prove that the components of the second kind need no bound in the user (they are handled by `KG` and `QVRAt` there), and prove or state the condition "`keep(V′, σ(t − V))` is a prefix of `keep(V′, σ(a − V))`" for the nested `t`.
