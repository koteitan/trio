[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# copy-levels

every level of a copy column is a level of the source column, the image of one above `V`, or `V′` (`T2VRACopyLev3`)

Status: 🚨 open

## Lemma

`N = M[n]`, `P = M[n − 1]` (`n ≥ 2`, both with `Good3`, `P` with `VSmallRAll`), `V = v_P(r)`, `V′ = v_N(r + L)`, `f = shf V V′`. Let `i ≥ r` be a column of `P`, and take a frame of the copy column `i + L` in `N` where the trigger holds and the high part of the argument is nonzero. For every level `u` of `i + L` in `N` with `¬ v_N(i + L) < u`, one of:

1. `u` is a level of `i` in `P`, and `u ≤ V` if `i` is guarded (a descendant of `r` in row 1 in `P`);
2. `i` is guarded and `u = f(u′)` for a level `u′ > V` of `i` in `P`;
3. `i` is guarded, `u = V′`, and `V` is a level of `i` in `P`.

Lean: `T2VRACopyLev3`, `t2VRACopyEsc4_of_lev3`, `hE4_of_lev3`, `inv3V3_resCpF7` (`V3ACpFVpKG.lean`); the form without "`V` is a level of `i` in `P`": `T2VRACopyLev`, `t2VRACopyLev_of_3`, `t2VRACopyEsc4_of_lev` (`V3ACpFEscLev.lean`); `LevAt`, `PathLvAll` (`V3T2VRA.lean`, `V3VSRAll.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- No component and no bound occurs: it is a statement about which frames rewrite along the row-0 path of `i + L` in `N` and of `i` in `P`.
- User: `t2VRACopyEsc4_of_lev3`. In the cases 1 and 2 the conclusion of `T2VRACopyEsc4` holds (case 2 by the transport `qVRAt_sh_high`). In the case 3 `T2VRAK KG2T` applies at the level `V` of the source column and gives `QVRAt` of the frame of `N` at `V′` (`qVRAt_sh_Vp`), which contradicts the premise of `T2VRACopyEsc4`.
- Measured with `../probe_esc4.py` on capped samples of the 79 sets below 100 MB (600 matrices of type `t = 2` per set, `n = 2, 3`; `../esc4_small_cap600.log`): 184,452 pairs (frame, level), 0 exceptions. Case 1: 88,737 pairs (57,794 with a component of the subscript at the level, 45,548 of them at guarded and 12,246 at unguarded columns; 30,943 without a component). Case 2: 54,508 pairs. Case 3: 41,207 pairs, and `V` is a level of `i` in `P` in all of them. At an unguarded column every level with a component is a level of the source column.
- On the sets above 100 MB (1,500 matrices of type `t = 2` from each of expPt2, ext2, ext2n2, std_b, t2ext; `../../../fd-shift/probe_big.py`, `../../../fd-shift/big_cap1500.log`): 48,355 pairs, 0 exceptions, and no component escapes the three bounds.
- The same with 6,000 matrices per set (`../../../fd-shift/big_cap6000.log`): 190,795 pairs, 0 exceptions (case 1: 102,939; case 2: 53,611; case 3: 34,245, with `V` a level of `i` in `P` in all), and no component escapes the three bounds.
- On a second generation of the grafts of agent QN (416 standard matrices, `../../gen2.py`; `../esc4_gen2.log`, measured for the form without "`V` is a level"): 4,923 pairs, 0 exceptions.
- What a proof has to follow. The path of `i + L` in `N` goes through the copies `j + L` of the columns `j` on the path of `i` in `P` down to `r + L`; a frame of a guarded copy column rewrites exactly when its source frame does (the trigger moves with `sh`), and the levels there are `f(v_P(j))` (`copyFacts_step` in `V3ACpFVpRoot.lean` gives the copy facts for arbitrary valuations). Below `r + L` the path of `N` passes through the seed columns `q = P_0(x)`, …, `r` and then the columns above `r`, where the values of `N` and of `P` differ; `T2VRAPre` compares the levels of the columns before `x` in `N` with those in `M`, not with those in `P`. The case 1 at a guarded column also needs an inequality between values (`u ≤ V`).
- The levels below `r + L`, measured with `probe_lev.py` on the same capped samples (`lev_small_cap600.log`; pairs `(M, n)`: 40,936 in the case qr, 6,002 in sv, 15,272 in qn, 3,216 in C):
  - The path levels of the copy root `r + L` in `N` are: `V` (in every pair of sv, qn, C and in 20,468 pairs of qr); path levels of `r` in `P`; in qn and C the value `v_N(q) = V′` (every pair); and, in 2,787 pairs of qn and 2 of C, a level below `V` that is not a level of `r` in `P`.
  - "Every path level of `r` in `N` is a path level of `r` in `P`" is false: 2,586 pairs of qr, 2,183 of qn, 2 of C, none of sv. Smallest example: `(0,0,0)(1,1,1)(2,1,0)(3,2,1)`, `n = 2`: `r` has the path levels `0`, `ω` in `M[2]` and none in `M[1]`.
  - The statement of this directory has no exception on the same sample, so its premises (a frame of a copy column with a trigger and a nonzero high part, `u ≤ v_N(i + L)`) exclude these pairs. A proof cannot go through "the levels of `r` in `N` are levels of `r` in `P`".
- No proof was attempted.
