[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# engine-on-call-set

the engine for an arbitrary set of calls, not tied to `DepX` and `glueQ`

Status: ✅ proved

## Lemma

Let `D` be the set of changed calls (a call is `(o, i)` or `(v, i)`), `E` a set of calls (the chain that carries the relation), `Bo`, `Bv` the base calls, `X ≤ |M|` a bound with `E ⊆ {i < X}`, and let `σ` be a valuation with:

- `σ` equals `ρ` at every call with a column `< X` outside `D`,
- at every non-base call of `E`, `σ` satisfies the defining equation of `M`,
- every non-base call of `E` has exactly one dependency in `D`, and that dependency is in `E` (`OShapeS`, `VShapeS`),
- the relation (`RO` for `o`, `RS` for `v`) holds at the base calls,
- at an `o` frame of `E` whose `D` child is an `o` base: the upper bound of the parent, or no trigger on the new side, or "a zero argument of the base stays zero" (`hLeaf`).

Then the relation holds at every call of `E`; in particular `fsD(ρ.o i, η) ≤ σ.o i` for every `(o, i)` in `E`.

Lean: `Ytosk.ALbE.lb_engine_chain` (the induction on the rank), `lb_engine_chain'` (the conclusion for all calls of `E`), `lb_chain_fsD` (the lower bound at an `o` call of `E`), `lb_engine_set` (the case `E = D`), `OShapeS`, `VShapeS` (`V3ALbESet.lean`); `lb_engine_val`, `lb_val_fsD` (the value form, without `D` and `X`), `OShapeV`, `VShapeV`, `lb_engine_depX` (the form on the calls that reach `o(x)`, from the existing shapes `OShapeD`, `VShape`) (`V3ALbEVal.lean`); `lb_engine_depS`, `lb_depS_fsD` (the form on a closure `DepS M SE` inside `D = DepS M S`, from the shapes `OShW`, `VSh` of the order side) (`V3ALbEDepS.lean`); `lb_assemble`, `lb_assemble_fsD` (two matrices, the hypotheses of `t2_assembleOT`) (`V3ALbEAsm.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Interface: the Lean statement (`Ytosk/lean/Ytosk/V3ALbESet.lean`, namespace `Ytosk.ALbE`; green, `leanman check` exit 0, axioms `propext`, `Classical.choice`, `Quot.sound`; the module `Ytosk.V3ALbESet` is built and can be imported). `M` is the old matrix `A`, `ρ` its valuation, `σ` the valuation of `N = A[n]` (any valuation), `D`, `E : Bool → Nat → Prop` (`true` = `o`, `false` = `v`), `Bo`, `Bv : Nat → Prop`, `X : Nat` (for `t = 2`: `X = x`, or `X = r + 1` with the base `(o, r)`).

  ```
  theorem lb_engine_chain' (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
      {D E : Bool → Nat → Prop} {Bo Bv : Nat → Prop} {X : Nat} (hXM : X ≤ M.length)
      (hEX : ∀ b i, E b i → i < X)
      (hOffO : ∀ i, i < X → ¬ D true i → σ.o i = ρ.o i)
      (hOffV : ∀ i, i < X → ¬ D false i → σ.v i = ρ.v i)
      (hBo : ∀ i, Bo i → RO η (ρ.o i) (σ.o i))
      (hBv : ∀ i, Bv i → RS η (ρ.v i) (σ.v i))
      (hEo : ∀ i, E true i → ¬ Bo i → σ.o i = oRhs M σ i)
      (hEv : ∀ i, E false i → ¬ Bv i → σ.v i = vRhs M σ i)
      (hOS : ∀ i, E true i → ¬ Bo i → OShapeS M D E i)
      (hVS : ∀ i, E false i → ¬ Bv i → VShapeS M D E i)
      (hSo : ∀ i, E true i → Single (σ.o i))
      (hSv : ∀ i, E false i → isOT (σ.v i) = true)
      (hLeaf : ∀ i L c R, E true i → ¬ Bo i → ¬ D false i → children M i = L ++ c :: R → Bo c →
        σ.o i ≤ ρ.o i ∨ (∀ s' y', σ.o c = psi s' y' z → ¬ Trig (ρ.v i) (preState M ρ i L) s' y') ∨
          (∀ s, ρ.o c = psi s z z → ∃ s', σ.o c = psi s' z z)) :
      (∀ i, E true i → RO η (ρ.o i) (σ.o i)) ∧ (∀ i, E false i → RS η (ρ.v i) (σ.v i))
  ```

  - `lb_chain_fsD` has the same hypotheses and the conclusion `E true i → fsD (ρ.o i) η ≤ σ.o i`. `lb_engine_chain` is the form with the rank and with `EngLBG η ρ σ Bo b i` (`V3LBEngineG.lean`: `RO` and "if `i` is not a base, a zero argument stays zero", or `RS`). `lb_engine_set` is the case `E = D`.
  - `OShapeS M D E i`: either `E false i` and every child of `i` is uncounted; or `¬ D false i` and `children M i = L ++ c :: R` with `c` counted, `E true c`, every child in `R` uncounted, no counted child in `L` in `D`.
  - `VShapeS M D E i`: `entry M 1 i ≠ 0`, the row-1 parent of `i` is not in `D`, and either `entry M 2 i = 0` and `upg M i = some k` with `E false k` (any `k`, not only `i + 1`); or `entry M 2 i ≠ 0` and `children M i = L ++ [j]`, `col M j = bump M i`, `children M j = K ++ [k]`, `E true k`, no `d ∈ K` in `D`, and for every bump child `d ∈ L` no child of `d` in `D`.
  - Neither `DepX` nor `glueQ` nor the last column occurs. A base may be an `o` call or a `v` call, in any number. `E ⊆ D` and `Bo`, `Bv ⊆ E` are not required.
  - Value form `lb_engine_val` (`V3ALbEVal.lean`, green, module built): no `D` and no `X`. Hypotheses `hEM : ∀ b i, E b i → i < M.length`, `hBo`, `hBv`, `hEo`, `hEv`, `hSo`, `hSv` as above, `hOS : … → OShapeV M ρ σ E i`, `hVS : … → VShapeV M ρ σ E i`, and `hLeaf` with `σ.v i = ρ.v i` in place of `¬ D false i`; the same conclusion. `OShapeV`, `VShapeV` are `OShapeS`, `VShapeS` with "not in `D`" replaced by "`σ` has the value of `ρ`" (`σ.v i = ρ.v i`, `σ.o d = ρ.o d`, `σ.v m = ρ.v m` for the row-1 parent `m`). It is `lb_engine_chain'` with `D` = the calls where `σ` differs from `ρ`.
  - Form for the calls that reach `o(x)`, `lb_engine_depX` (`V3ALbEVal.lean`): `D = E = DepX M x` below `X`, with the existing shapes `OShapeD M x i`, `VShape M x i` (as `hOS_t1X` with `oShapeD_of_oShape`, and `dv_shapeX`, give them) and `hScO`, `hScU`, `hScB` ("the dependency in the set lies below `X`"). These are the hypotheses of `lb_engine_gen` with `σ.o i = oRhs M σ i`, `hOffO`, `hOffV` in place of the glued valuation. It fits class cnt with `X = x` and `Bo = {q}`.
  - Form for closures of seeds, `lb_engine_depS` (`V3ALbEDepS.lean`, green, module built): `D = DepS M S` (the set of the order side, `S` its seeds), chain `E = DepS M SE` below `bnd`, bases = the seeds `SE` (`hsub : ∀ b j, SE b j → DepS M S b j`). The shapes are taken in the form of `V3T2Top.lean`: `hDvNil : ∀ c, c < bnd → DepS M S false c → CL M c = []`, `hOSh : OShW M S W bnd` (`oShW_of_oSh` converts `OSh`), `hVSh : VSh M S bnd`, as `qr_shapes`, `sv_shapes`, `qn_shapes`, `qu_shapes`, `qnu_shapes` give them. Extra hypotheses: a non-base call of the chain is neither a seed of `S` nor a weak call (`hnSo`, `hnSv`), and the dependency in the chain lies below `bnd` (`hScO`, `hScU`, `hScB`). `oShapeS_of_depS`, `vShapeS_of_depS` are the per-call bridges: the chain call has a dependency in the chain by construction (`depS_o_cases`, `depS_v_cases`), and the shape of `D` says that it is the only dependency in `D`.
  - Form for two matrices, `lb_assemble` (`V3ALbEAsm.lean`, green, module built): the hypotheses of `t2_assembleOT` (`V3ExpT2AO.lean`) with the same names — structural agreement of `M` and `N` before `bnd` (`hchA`, `he`, `hpar1`, `hupg`, `hcnt`, `hxSW`, `hupS`, `hbjN`, `hbjS`, `hbkS`), the shape of `D = DepS M S` (`hDvNil`, `hOS`, `hVSh`) — plus `Cons N σ`, `Good3 N σ`, the values outside `D` (`hoff`, the conclusion of `t2_off_gen`), `hsub`, `hnSo`, `hnSv`, the bases and `hLeaf`. "`σ` satisfies the equation of `M`" is derived (`oRhs_eq_chain`, `vRhs_eq_chain`), and so are `hSo`, `hSv` and the bounds `hScO`, `hScU`, `hScB`. No class lemma uses this form so far; it has not been instantiated.
  - What a class lemma has to supply: `D` (the calls with a column `< x` whose value changes; `hOffO`, `hOffV` say that nothing else below `x` changes), the chain `E` from the base up to `(o, Rt)`, the base with `RO` (both bounds; strict lower bound or `η ≠ 0`), "`σ` satisfies the equation of `A`" at the non-base calls of `E` (from `Cons N σ` and the equality of the two right sides), the two shapes, `hSo`, `hSv` (from `Good3 N σ`), and `hLeaf`.
- Why `D` and `E` are separate: for `t = 2` some changed calls carry no lower bound (see the false forms below). They are in `D` and not in `E`. A changed call that is not in `E` only has to stay out of the frames of the non-base calls of `E`.
- Users of the engine (2026-11-15): class upg uses `lb_chain_fsD` with `D = E` = the calls before `r` that reach `o(x − 1)` in `A.take x`, together with `(o, r)`; base `(o, r)`, `X = r + 1` (`t2_engine_upg`, `V3ALbUMain.lean`). Class bump uses `lb_engine_chain'` with `D = E` = the calls before `r + 1` that depend on `o(r)` (`DX M r (r + 1)`), base `(o, r)`, `X = r + 1` (`t2_engine_bump`, `V3ALbBMain.lean`; its shapes come from the prefix `M.take (r + 1)`, `V3ALbBShape.lean`). Class cnt uses the older `lb_engine_gen` (`t2_engine_cnt`, `V3ALbCMain.lean`): there the changed calls are the calls that reach `o(x)`.
- Measured (`probe_walk.py`; 33 sets, at most 4,000 sampled matrices each, `n = 2, 3, 4`; log `walk_33sets_cap4000_n4.log`; 33,346 matrices of type 2 and 100,038 pairs `(A, n)`: cnt 61,110, bump 26,961, upg 11,967). `D` = the calls below `x` whose value changes. Walk down from `(o, Rt)` (`Rt` = the last root) as long as the call satisfies the equation of `A` with `σ` and has the shape w.r.t. `D`; the walk stops at the first call where one of the two fails (`sb`). `rb` = the lowest call of the walk such that the relation holds at it and at every call above it. Every count below has 0 failures.
  - The walk never leaves `D`; `sb` is `(o, q)` or `(o, P_0(q))`, and so is `rb`. In all three classes the base is an `o` call. No `v` call is needed as a base.
  - cnt: `sb = rb = (o, q)` for every `n` (61,110). The equation of `A` holds at `(o, q)` with `σ`; only its child `x` is outside the scope.
  - upg: `sb = rb = (o, q)` for every `n` (11,967). The equation fails at `(o, q)` (`x` becomes a counted child).
  - bump: `sb = (o, q)` in 20,529 pairs and `sb = (o, P_0(q))` in 6,432 pairs. For `n = 2, 3`: `rb = sb`. For `n = 4`: `rb = (o, P_0(q))` in 7,643 of 8,987, and `rb = (o, q)` in 1,344; in 5,499 the lower bound fails at `(o, q)` and holds from `(o, P_0(q))` upward. (The agents of the classes report `q = r` in cnt and upg and `P_0(q) = r` in bump: the base is `(o, r)`, `r = P_2(x)`, in every class.)
  - With `E` = the closure of `rb` under dependents (calls below `x`) and the single base `rb`: every call of `E` other than `rb` is in `D`, satisfies the equation of `A` with `σ`, has the shape w.r.t. `D` with its dependency in `E`, and carries the relation (1,420,620 calls). The closure is larger than the walk in 51,744 pairs (side branches), which does not matter.
  - Calls of `D` outside this closure exist in every pair of bump and upg and in no pair of cnt.
  - Scope form (`probe_walk.py`; 8 sets, at most 2,500 sampled matrices each, `n = 2, 3, 4`; log `walk_scope_8sets_cap2500_n4.log`; cnt 9,408 pairs, upg 1,968, bump 5,586): with `X = col(rb) + 1`, the changed calls with a column `≤ col(rb)` are exactly the closure of `rb` in every pair of cnt and upg, so `lb_engine_set` (`E = D`) applies there with `X = q + 1`. In bump this holds in the 2,268 pairs with `rb = (o, P_0(q))` and fails in the 3,318 pairs with `rb = (o, q)`: there `(v, q)` is a changed call at the column of `rb` outside the closure.
  - Larger `n` (`probe_walk.py`; std_a, Cprime, graftM36, 500 sampled matrices each, `n = 2 … 6`; log `walk_3sets_cap500_n6.log`; 696 matrices of type 2, 3,480 pairs, 0 failures): cnt and upg have `rb = (o, q)` for every `n`. bump has `rb = (o, P_0(q))` in 181 of 278 matrices at `n = 4` and in all 278 at `n = 5` and at `n = 6`: the base of bump is `(o, P_0(q))`, and it does not move further up.
  - The two large `t = 2` sets (`probe_walk.py` under the shared lock; t2ext and expPt2, 3,000 sampled matrices each, `n = 2, 3, 4`; logs `walk_t2ext_cap3000_n4.log`, `walk_expPt2_cap3000_n4.log`; 3,030 and 9,000 pairs): the same results, 0 failures; `sb` and `rb` are `(o, q)` or `(o, P_0(q))`.
  - The pairs of bump with `sb = (o, P_0(q))` (1,488 in these 8 sets) are exactly those where `q` is the target of an upgrade and `x` is its last child: `q` is topped in `A`, so it is not a counted child of `P_0(q)` in `A`, and it is one in `N`.
  - Frame types on the walk: last counted child 747,336; subscript only 181,647; bump frame 181,647; upgrade frame 66,921.
  - `hLeaf` at the frame above `rb` (when it is an `o` frame; 72,925 frames): the first alternative (`σ.o i ≤ ρ.o i`) holds in every instance. cnt and upg: the third alternative holds in every instance too. bump: with base `(o, q)` only the first holds (15,030); with base `(o, P_0(q))` the third holds as well.
  - `hSo`, `hSv` (single / standard form of the new values on the walk) and the relation at `(o, Rt)` hold in every pair.
- False forms (found by `probe_set.py` and `probe_walk.py`; the earlier measurement `tmp/claude/t2base.py` used `n = 2, 3` only; the agents of `lb-t2-bump` and `lb-t2-upg` found the same independently, with counts, see their READMEs):
  - `RS` at the `v` bases `(v, q)` (bump) and `(v, x − 1)` (upg) is false already for `n = 2`: the last summand `W` of the old value has a successor argument (`W = ω^(P + 1)` for bump, `W = ω` for upg), so the field `isSucc y = false` of `RO` fails. Smallest: bump `(0,0,0)(1,1,1)(2,1,1)` (`v_A(1) = ω^2`, `v_N(1) = ω`); upg `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(2,1,0)(1,1,1)` (`v_A(6) = ω`, `v_N(6) = 1`).
  - The lower bound at `(v, q)` and at `(o, q)` in class bump is false for `n ≥ 4`. `(0,0,0)(1,1,1)(2,1,1)`, `n = 4`: `v_A(1) = ω^2`, `v_N(1) = ω`, `fsD(v_A(1), 2) = ω·2`; `o_A(1) = Ω_{ω^2}`, `o_N(1) = ψ_ω(Ω_{ω·4})`, `fsD(o_A(1), 2) = Ω_{ω·2} > o_N(1)`. At `(o, 0) = (o, P_0(q))` the bound holds: `o_N(0) = ψ_0(Ω_{ω·4})`, `fsD(o_A(0), 2) = ψ_0(Ω_{ω·2})`.
  - The lower bound at `(v, x − 1)`, at `(o, x − 1)` and at a call between `x − 1` and `q` in class upg is false for `n ≥ 4`. `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(2,1,0)(1,1,1)` (`x − 1 = 6`, `q = 0`), `n = 4`: `v_A(6) = ω → 1`, `o_A(6) = Ω_ω → Ω_1`, `o_A(4) = ψ_{ω^2}(Ω_ω) → ψ_{ω^2}(Ω_1)`, and `fsD(·, 2)` of the old values is larger. The bound holds at `(o, q) = (o, 0)`.
  - For `n = 2, 3` these bounds hold only because `fsD(·, 0)` and `fsD(·, 1)` are small. Measure with `n ≥ 4`.
- The proof is the proof of `lb_engine_gen` with `σ` in place of the glued valuation: `oRhs_frame_gen`, `v_upgQ`, `v_bumpQ` are already stated for an arbitrary second valuation. The bump term of `σ` is computed inside the proof (`sib_before_lt` gives that the children of an earlier bump child lie below `X`).
- In `t = 0` the glued valuation `glueQ` turned out to equal `σ` on every column. Stating the engine directly with `σ` removes that detour.
