/-
**V3AC2Root (2026-11-15): case C2 of `t = 2`, the root `r` in `M[n]`.**

Case C2: `P_0(x) = q ≠ r`, `q` is not the last counted child of `r`, and `x − 1` upgrades.  In `N = M[n]` the counted
children of `r` are those of `M` followed by `q` (`T2C2Kids`, from `C2Kids6`).  Write `CL M r = Lc₀ ++ [c₀]`.

Three statements about `r` are hypotheses of `translation_order_res30`:
- `T2C2RootRel4` (`hC2R4`): the state after `CL M r` in `N` is equal to, or `◁`, the state in `M`;
- `SeedFr QPF M r L r` and `SeedFr QVF M r L r` (the fields `C2r` of `hVF21`): the frames of `r` in `N`.

They are proved here from the open lemmas `C2Kids6`, `T2BelowAtV3U2`, `T2VRASeedC` and two residuals:
- `C2LastRwHi`: the relation of the states after `c₀`, only when the frame of `c₀` at `r` rewrites in `M` and the
  arguments of `o(c₀)` in `N` and in `M` have different high parts at `Ω_{s+1}`;
- `C2QFrameM`, for the one new frame of `r`, the frame of `q`.  It does not mention `q`'s value: the state `X′`
  after `CL M r` in `N` and the state `X_M` of `r` in `M` have a kind of `PH3cKindG` at the level `s′ = v_N(q)`, and
  the components of `s′` at the levels `≤ v(r)` are dominated.  (Stronger intermediate forms: `C2QFrameD`, with the
  kind of the frame of `q` itself; `C2QFrameW`: `QPHs`, `QFC`, and `QVSF` when that frame does not rewrite with a
  nonzero high part, which uses `T2VRASeedC`.)

**2026-11-16.**  The domination field of `C2QFrameM` and `C2QFrameD` (every component of `s′` at a level `u ≤ v(r)`
is `≤ Ω_{s′}`, `≤ X′`, or `≤` a component of `v(r)`) is false on grafted standard C2 matrices (measured; the smallest
has 34 columns; `agents/std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/c2-q-frame`).  The frame of `q`
is proved from the residual `C2QCut` in `V3AC2QCut.lean` (through `C2QFrameX`, `V3AC2QX.lean`): use the entry points
`hC2r_QPF_of_qCut`, `hC2r_QVF_of_qCut`, `hVF21_of_qCut`, `hVF21_of_below_cut` there.  The entry points with `M` and
`D` in the name below are kept, but their hypothesis is false.  `V3AC2QCutL.lean` proves both targets (`hC2R4` and
the fields `C2r`) from one residual, `C2QCutL`: `hC2R4_of_cutL`, `hC2r_QPF_of_below_cutL`, `hC2r_QVF_of_below_cutL`,
`hVF21_of_below_cutL`; then `C2LastRwHi` is not needed.  `V3AC2QCutA.lean` proves `v_N(q) ⊴ v_M(q)` (`qnS_lhdE`) and
reduces `C2QCutL` to `C2QCutA`, the cut at the subscript `v_M(q)` (no `◁` in the residual): `hC2R4_of_cutA`,
`hC2r_QPF_of_below_cutA`, `hC2r_QVF_of_below_cutA`, `hVF21_of_below_cutA`.  `V3AC2QCutB.lean` proves the first field of
`C2QCutA` from the sibling hypothesis `HSibColV3`; the last residual is the cut alone, `C2QCutB`: `hC2R4_of_cutB`
(from `C2QCutB` alone), `hC2r_QPF_of_below_cutB`, `hC2r_QVF_of_below_cutB`, `hVF21_of_below_cutB`.

Entry points (all with exactly the types of the hypotheses of the top theorem):
- `hC2R4_of_rwHi` (`C2Kids6`, `T2BelowAtV3U2`, `C2LastRwHi`); `hC2R4_of_rw` (the same with `C2LastRw`);
- `hC2r_QPF_of_qM`, `hC2r_QVF_of_qM`, `hVF21_of_qM` (`C2Kids6`, `T2BelowAtV3U2`, `hC2R4`, `C2QFrameM`);
  `hC2r_QPF_of_qD`, `hC2r_QVF_of_qD`, `hVF21_of_qD` (`C2Kids6`, `T2BelowAtV3U2`, `hC2R4`, `C2QFrameD`);
  `hC2r_QPF_of_qW`, `hC2r_QVF_of_qW`, `hVF21_of_qW` (`C2Kids6`, `T2BelowAtV3U2`, `T2VRASeedC`, `C2QFrameW`);
  `hC2r_QPF_of_q`, `hC2r_QVF_of_q`, `hVF21_of_q` (`C2Kids6`, `T2BelowAtV3U2`, `C2QFrame`);
- `kids_field2_holds`: the second field of `C2Kids6` from `T2BelowAtV3U2` (`V3AC2Kids.hK6_of_below`: `C2Kids6`
  itself, and the versions of the entry points without `C2Kids6`).

What is proved:
- the frames of `r` before `c₀` are those of `M` (the values agree by `T2C2Kids`): `m_frames`;
- `C2LastShape` (the value of `c₀` in `N` is equal to, or `◁`, its value in `M`; when its subscript changes, `c₀`
  is argument-free in `M` and the subscript goes down by `◁`) holds from `T2BelowAtV3U2` (`c2LastShape_holds`):
  - `C2LastV`, the subscript of `c₀` (`c2LastV_holds`): `P₁(c₀) = r`, `BumpInfo` of `c₀` from the engine below `x`,
    `v_bump_lhdW` with the absorption `AbsAt` at `c₀` from `AbsWNxU`, whose two bad shapes are impossible at `c₀`;
  - from `C2LastV` to `C2LastShape` (`c2LastShape_of_v`): the frame shape of `c₀` given by the engine
    (`frameShape_below`) and `o_frame_lhdS`;
- the frame of `c₀` at `r` (`seedFr_QPF_C2`, `seedFr_QVF_C2`): `QPHs`, `QF3s`, `QFCo` by the lowering lemmas
  `qT2P_low`, `qT2F_low`, `qFCo_low`; `QVSF` by `vs_changed_bound`;
- the frame of `q`: `QF3s` is vacuous (`CL M r ≠ []`, `t2_qn_struct`).  `QVSF` and `QFC` from the domination of
  the components of `s′` (`c2QFrame_of_D`): in `FrameDom V X′ s′ (H s′ Y)` the components of `X′` are dominated
  because `X′` is equal to, or `◁`, the state `X_M` of `r` in `M` (`T2C2RootRel4`) and `H(s′, Y) < X_M` (the seed
  fact of `T2BelowAtV3U2`).  `QPHs` from the kind of `X′` against `X_M` (`c2QFrameD_of_M`): the kind is kept when
  the argument of the child goes down (`ph3cKindG_squeeze`), and the argument of `o_N(q)` is at most `X_M`.
  Alternatively `QVSF`, when the frame rewrites with a nonzero high part, is `QVRAt` at the level `v(r)`, a field of
  `T2VRASeedC` (`c2QFrame_of_W`);
- `T2C2RootRel4` when the frame of `c₀` does not rewrite in `M` (`t2C2RootRel4_of`, `lhdE_step_nn'`), and when it
  rewrites with the same high part (`lhdE_step_same_hi`, `c2LastRw_of_hi`);
- under `ψ_V` the root relation holds in all cases (`t2C2Root_psi_of`, `node_lhdD`);
- `C2LastRwHi` from the no-crossing condition `C2NoCross` (`argRel_subtree`, `c2LastRwHi_of_noCross`): by induction
  along the last counted children inside the subtree of `c₀`, the argument of `o(i)` in `N` is equal to, or `◁`, the
  one in `M`.  `C2NoCross` is a sufficient condition, not a consequence of `C2LastRwHi`;
- the second field of `T2C2Kids6` follows from `C2LastShape` (`kids_field2_of_shape`);
- the value of `q` in `M[n]` from the value of `r` in `M[n − 1]` (`C2_qvalue`, `C2_qvalue_V`):
  `o_N(q) = ψ_{s′}(step(s′, 0, s′, σ(X_{n−1})))`, by the copy facts of the first copy block, without the C1
  condition `un` of `C_frameV3`.  It is not used by the entry points; it is the first step of a proof of `C2QFrameW`.
-/
import Ytosk.V3KAG2Prefix

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- `T2C2Kids` at every C2 configuration, from `C2Kids6`. -/
theorem kids_of6 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (h : C2Kids6 M ρ) : C2Kids M ρ :=
  c2Kids_of3 hM hS I hz h2 (c2Kids3_of4 hM hS I hz h2 (c2Kids4_of5 hM hS I hz h2
    (c2Kids5_of6 hM hS I hz h2 h)))

/-- **C2, the last counted child `c₀` of `r` in `M`**: its value in `M[n]` is equal to, or `◁`, its value in `M`;
when its subscript changes, `c₀` is argument-free in `M` and the subscript goes down by `◁`.  It holds from
`T2BelowAtV3U2` (`c2LastShape_holds`). -/
def C2LastShape (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∀ Lc0 c0, CL M r = Lc0 ++ [c0] →
      LhdE (σ.o c0) (ρ.o c0) ∧
      (σ.v c0 ≠ ρ.v c0 → ρ.o c0 = psi (ρ.v c0) z z ∧ Lhd z (σ.v c0) (ρ.v c0))

/-- **C2, a rewriting frame of `c₀`**: when the frame of `c₀` at `r` rewrites in `M`, the state after `c₀` with the
value of `M[n]` is equal to, or `◁`, the state in `M`.  It follows from the residual `C2LastRwHi`
(`c2LastRw_of_hi`). -/
def C2LastRw (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∀ Lc0 c0 s y s' y', CL M r = Lc0 ++ [c0] → ρ.o c0 = psi s y z → σ.o c0 = psi s' y' z →
      (lt (spArg (ρ.v r) z (sumN (Lc0.map ρ.o))) y = true ∧ lt (psi (ρ.v r) z z) (psi s y z) = true) →
      LhdE (step (ρ.v r) (spArg (ρ.v r) z (sumN (Lc0.map ρ.o))) s' y' z)
        (step (ρ.v r) (spArg (ρ.v r) z (sumN (Lc0.map ρ.o))) s y z)

/-- **C2, the frame of `q` at `r` in `M[n]`**: the state before `q` is the state after `CL M r`.  It follows from the
residual `C2QFrameW` and `T2VRASeedC` (`c2QFrame_of_W`). -/
def C2QFrame (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n →
    (∀ m, 1 ≤ m → m < n → ∀ τ, Cons (G2 M r L m) τ → Good3 (G2 M r L m) τ) →
    ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
      G.QPHs (ρ.v r) ((CL M r).map σ.o) (σ.o q) ∧ QVSF (ρ.v r) ((CL M r).map σ.o) (σ.o q) ∧
        QFC (ρ.v r) ((CL M r).map σ.o) (σ.o q)

/-- A statement at every C2 configuration of `M`. -/
def C2At (P : Mat → Valn → Nat → Nat → Nat → Prop) (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → P M ρ r L q

/-! ## Lists -/

/-- A frame of `l ++ [q]` is the frame of `q`, or a frame of `l`. -/
theorem snoc_split {l : List Nat} {q : Nat} {Lc : List Nat} {c : Nat} {R : List Nat}
    (h : l ++ [q] = Lc ++ c :: R) :
    (Lc = l ∧ c = q) ∨ ∃ R', l = Lc ++ c :: R' := by
  rcases List.eq_nil_or_concat R with hR | ⟨R', q', hR⟩
  · left
    rw [hR] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at h2
    exact ⟨h1.symm, h2.symm⟩
  · right
    rw [hR, List.concat_eq_append] at h
    have h' : l ++ [q] = (Lc ++ c :: R') ++ [q'] := by rw [h]; simp
    exact ⟨R', (List.append_inj' h' rfl).1⟩

/-- **The frames of `r` in `M` with the values of `M[n]`**: before the last counted child `c₀` they are the frames of
`M`; at `c₀` the property is carried by `hlast`. -/
theorem m_frames {Q : T → List T → T → Prop} {M : Mat} {ρ σ : Valn} {r : Nat} {Lc0 : List Nat} {c0 : Nat}
    (hv : σ.v r = ρ.v r) (hclM : CL M r = Lc0 ++ [c0]) (hsame : ∀ d ∈ Lc0, σ.o d = ρ.o d)
    (hlast : Q (ρ.v r) (Lc0.map ρ.o) (ρ.o c0) → Q (ρ.v r) (Lc0.map ρ.o) (σ.o c0))
    (hQ : ∀ (Lc : List Nat) (c : Nat) (R : List Nat), CL M r = Lc ++ c :: R → Q (ρ.v r) (Lc.map ρ.o) (ρ.o c)) :
    ∀ (Lc : List Nat) (c : Nat) (R : List Nat), CL M r = Lc ++ c :: R → Q (σ.v r) (Lc.map σ.o) (σ.o c) := by
  intro Lc c R hCL
  have hCL0 := hCL
  rw [hclM] at hCL
  by_cases hR : R = []
  · rw [hR] at hCL
    obtain ⟨h1, h2⟩ := List.append_inj' hCL rfl
    simp only [List.cons.injEq, and_true] at h2
    rw [← h1, ← h2, hv, List.map_congr_left hsame]
    exact hlast (hQ Lc0 c0 [] hclM)
  · have hdl : (Lc ++ c :: R).dropLast = Lc0 := by rw [← hCL]; simp
    rw [List.dropLast_append_of_ne_nil (by simp)] at hdl
    have hLs : ∀ d ∈ Lc, d ∈ Lc0 := fun d hd => by rw [← hdl]; exact List.mem_append_left _ hd
    have hcs : c ∈ Lc0 := by
      rw [← hdl]
      apply List.mem_append_right
      obtain ⟨r0, rs, rfl⟩ := List.exists_cons_of_ne_nil hR
      simp
    rw [hv, List.map_congr_left (fun d hd => hsame d (hLs d hd)), hsame c hcs]
    exact hQ Lc c R hCL0

/-! ## The root relation -/

/-- **`T2C2RootRel4`** from `T2C2Kids`, the `◁` of the last child, and the residual for a rewriting frame of the last
child. -/
theorem t2C2RootRel4_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (I : Inv3W M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hK : T2C2Kids M ρ r L q) (hSh : C2LastShape M ρ r L q) (hRw : C2LastRw M ρ r L q) :
    T2C2RootRel4 M ρ r L q := by
  intro n hn σ hCN hGN
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hrM : r < M.length := by omega
  rcases (CL M r).eq_nil_or_concat with hnil | ⟨Lc0, c0, hT⟩
  · left; simp [hnil]
  rw [List.concat_eq_append] at hT
  obtain ⟨hclN, hvr, hkids⟩ := hK n hn σ hCN hGN
  obtain ⟨hpre, hlast⟩ := hkids Lc0 c0 hT
  obtain ⟨hrel, -⟩ := hSh n hn σ hCN hGN Lc0 c0 hT
  have hc0CL : c0 ∈ CL M r := by rw [hT]; simp
  have hc0M : c0 < M.length := (mem_children (cl_mem_children hc0CL)).2
  have hlN : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
  have hnL : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
  have hc0N : c0 < (G2 M r L n).length := by rw [hlN]; omega
  obtain ⟨y, hy⟩ := o_form I.cons I.good hc0M
  obtain ⟨y', hy'⟩ := o_form hCN hGN hc0N
  obtain ⟨hsM, hpM⟩ := cl_vals I.cons I.good hrM
  rw [hT, List.map_append, List.map_singleton] at hsM hpM
  have hmapN : (CL M r).map σ.o = Lc0.map ρ.o ++ [σ.o c0] := by
    rw [hT, List.map_append, List.map_singleton, List.map_congr_left hpre]
  have hmapM : (CL M r).map ρ.o = Lc0.map ρ.o ++ [ρ.o c0] := by
    rw [hT, List.map_append, List.map_singleton]
  have hotN : isOT (σ.o c0) = true := hGN.ot_o c0 hc0N
  rw [hmapN, hmapM, hy, hy']
  rw [hy] at hsM hpM hrel
  rw [hy'] at hrel hotN
  have hp1 := List.pairwise_append.mp hpM
  have hsN : ∀ t ∈ Lc0.map ρ.o ++ [psi (σ.v c0) y' z], Single t := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hsM t (List.mem_append_left _ ht)
    · simp at ht; rw [ht]; exact ⟨hotN, _, _, rfl⟩
  have hpN : (Lc0.map ρ.o ++ [psi (σ.v c0) y' z]).Pairwise (fun a b => b ≤ a) := by
    refine List.pairwise_append.mpr ⟨hp1.1, by simp, fun t ht b hb => ?_⟩
    simp at hb; rw [hb]
    exact le_trans hrel.le (hp1.2.2 t ht _ (by simp))
  rw [spArg_snoc hsN hpN, spArg_snoc hsM hpM]
  have hLs := sumN_dec (Lc0.map ρ.o) (fun t ht => hsM t (List.mem_append_left _ ht)) hp1.1
  have hBc : ∀ q ∈ summands (spArg (ρ.v r) z (sumN (Lc0.map ρ.o))), psi (ρ.v c0) y z ≤ q := by
    apply spArg_summands_ge ⟨_, _, rfl⟩ (sumN (Lc0.map ρ.o)) z hLs.1
    · rw [hLs.2]; intro q hq; exact hp1.2.2 q hq _ (by simp)
    · simp [summands]
  by_cases ht : lt (spArg (ρ.v r) z (sumN (Lc0.map ρ.o))) y = true ∧
      lt (psi (ρ.v r) z z) (psi (ρ.v c0) y z) = true
  · exact hRw n hn σ hCN hGN Lc0 c0 _ _ _ _ hT hy hy' ht
  · have hn' : ¬ (lt (spArg (ρ.v r) z (sumN (Lc0.map ρ.o))) y' = true ∧
        lt (psi (ρ.v r) z z) (psi (σ.v c0) y' z) = true) := by
      intro ht'
      have hy'z : y' ≠ z := by rintro rfl; exact T.not_lt_z _ ht'.1
      obtain ⟨yM, hyM, hle⟩ := hlast (σ.v c0) y' hy' hy'z
      rw [hy] at hyM
      simp only [psi.injEq] at hyM
      apply ht
      rw [hyM.1, hyM.2.1]
      exact ⟨lt_of_lt_of_le (show _ < y' from ht'.1) hle,
        lt_of_lt_of_le (show psi (ρ.v r) z z < psi (σ.v c0) y' z from ht'.2) (psi_le_psi_arg hle)⟩
    exact lhdE_step_nn' hrel hn' ht hBc

#print axioms t2C2RootRel4_of

/-- **The root relation under `ψ_V`** needs no residual for the rewriting frame: `ψ_V` of the state after `CL M r` in
`M[n]` is equal to, or `◁`, the one in `M` (`node_lhdD`, with `FrameDom` of the frame of `c₀` in `M`). -/
theorem t2C2Root_psi_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (I : Inv3W M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hK : T2C2Kids M ρ r L q) (hSh : C2LastShape M ρ r L q) :
    ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
      LhdE (psi (ρ.v r) (spArg (ρ.v r) z (sumN ((CL M r).map σ.o))) z)
        (psi (ρ.v r) (spArg (ρ.v r) z (sumN ((CL M r).map ρ.o))) z) := by
  intro n hn σ hCN hGN
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hrM : r < M.length := by omega
  rcases (CL M r).eq_nil_or_concat with hnil | ⟨Lc0, c0, hT⟩
  · left; simp [hnil]
  rw [List.concat_eq_append] at hT
  obtain ⟨hclN, hvr, hkids⟩ := hK n hn σ hCN hGN
  obtain ⟨hpre, hlast⟩ := hkids Lc0 c0 hT
  obtain ⟨hrel, -⟩ := hSh n hn σ hCN hGN Lc0 c0 hT
  have hc0CL : c0 ∈ CL M r := by rw [hT]; simp
  have hc0M : c0 < M.length := (mem_children (cl_mem_children hc0CL)).2
  have hlN : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
  have hnL : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
  have hc0N : c0 < (G2 M r L n).length := by rw [hlN]; omega
  obtain ⟨y, hy⟩ := o_form I.cons I.good hc0M
  obtain ⟨y', hy'⟩ := o_form hCN hGN hc0N
  obtain ⟨hsM, hpM⟩ := cl_vals I.cons I.good hrM
  rw [hT, List.map_append, List.map_singleton] at hsM hpM
  have hmapN : (CL M r).map σ.o = Lc0.map ρ.o ++ [σ.o c0] := by
    rw [hT, List.map_append, List.map_singleton, List.map_congr_left hpre]
  have hmapM : (CL M r).map ρ.o = Lc0.map ρ.o ++ [ρ.o c0] := by
    rw [hT, List.map_append, List.map_singleton]
  have hotN : isOT (σ.o c0) = true := hGN.ot_o c0 hc0N
  have hotM : isOT (ρ.o c0) = true := I.good.ot_o c0 hc0M
  have hdom := I.fc r hrM Lc0 c0 [] hT (ρ.v c0) y hy
  rw [hmapN, hmapM, hy, hy']
  rw [hy] at hsM hpM hrel hotM
  rw [hy'] at hrel hotN
  have hp1 := List.pairwise_append.mp hpM
  have hsN : ∀ t ∈ Lc0.map ρ.o ++ [psi (σ.v c0) y' z], Single t := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hsM t (List.mem_append_left _ ht)
    · simp at ht; rw [ht]; exact ⟨hotN, _, _, rfl⟩
  have hpN : (Lc0.map ρ.o ++ [psi (σ.v c0) y' z]).Pairwise (fun a b => b ≤ a) := by
    refine List.pairwise_append.mpr ⟨hp1.1, by simp, fun t ht b hb => ?_⟩
    simp at hb; rw [hb]
    exact le_trans hrel.le (hp1.2.2 t ht _ (by simp))
  rw [spArg_snoc hsN hpN, spArg_snoc hsM hpM]
  have hLs := sumN_dec (Lc0.map ρ.o) (fun t ht => hsM t (List.mem_append_left _ ht)) hp1.1
  have hBc : ∀ q ∈ summands (spArg (ρ.v r) z (sumN (Lc0.map ρ.o))), psi (ρ.v c0) y z ≤ q := by
    apply spArg_summands_ge ⟨_, _, rfl⟩ (sumN (Lc0.map ρ.o)) z hLs.1
    · rw [hLs.2]; intro q hq; exact hp1.2.2 q hq _ (by simp)
    · simp [summands]
  refine node_lhdD hotM hotN hrel hBc (fun hy'z => ?_) hdom
  obtain ⟨yM, hyM, -⟩ := hlast (σ.v c0) y' hy' hy'z
  rw [hy] at hyM
  simp only [psi.injEq] at hyM
  exact hyM.1.symm

#print axioms t2C2Root_psi_of

/-- **The second field of `T2C2Kids6`** (and of `T2C2Kids`) follows from the `◁` of the last child. -/
theorem kids_field2_of_shape {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (I : Inv3W M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hSh : C2LastShape M ρ r L q) :
    ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
      ∀ Lc0 c0, CL M r = Lc0 ++ [c0] →
        ∀ s y, σ.o c0 = psi s y z → y ≠ z → ∃ yM, ρ.o c0 = psi s yM z ∧ y ≤ yM := by
  intro n hn σ hCN hGN Lc0 c0 hT s y hsy hyz
  have hrx : r < r + L := par_lt M 2 _ _ hr
  obtain ⟨hrel, -⟩ := hSh n hn σ hCN hGN Lc0 c0 hT
  have hc0CL : c0 ∈ CL M r := by rw [hT]; simp
  have hc0M : c0 < M.length := (mem_children (cl_mem_children hc0CL)).2
  have hlN : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
  have hnL : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
  have hc0N : c0 < (G2 M r L n).length := by rw [hlN]; omega
  obtain ⟨yM, hyM⟩ := o_form I.cons I.good hc0M
  have hotN : isOT (σ.o c0) = true := hGN.ot_o c0 hc0N
  rw [hsy] at hrel hotN
  rw [hyM] at hrel
  rcases hrel with he | hl
  · simp only [psi.injEq] at he
    exact ⟨yM, by rw [hyM, he.1], by rw [he.2.1]⟩
  · rcases psi_lt_psi_z_iff.mp hl.1 with hss | ⟨hss, hyy⟩
    · exact absurd (G.lhd_sub_drop hl hss (isOT_sub hotN)) hyz
    · exact ⟨yM, by rw [hyM, hss], le_of_lt hyy⟩

#print axioms kids_field2_of_shape

/-! ## The frames of `r` -/

section
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (C : StepCtx3 M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r)
    (hK : T2C2Kids M ρ r L q) (hSh : C2LastShape M ρ r L q) (hQf : C2QFrame M ρ r L q)

include hM hS C hlen hr hq hqr hK hSh hQf

/-- **C2: the PH/FC3 seed frames of `r`** from `T2C2Kids`, `C2LastShape` and `C2QFrame`. -/
theorem seedFr_QPF_C2 : SeedFr QPF M r L r := by
  have I : Inv3W M ρ rk := coreW C.S C.I
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hrM : r < M.length := by omega
  have hpq := par0_q_t2 hM hS I hlen hr hq hqr
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hclne : CL M r ≠ [] := by
    have hq' : par M 0 (r + L) = some (r + (q - r)) := by rw [show r + (q - r) = q by omega]; exact hq
    have hpq' : par M 0 (r + (q - r)) = some r := by rw [show r + (q - r) = q by omega]; exact hpq
    exact (t2_qn_struct hX hJ hlen hr hq' (by omega) hpq').2.2.2.2
  intro n hn hlow σ hCN hGN Lc c R hcl
  obtain ⟨hclN, hvr, hkids⟩ := hK n hn σ hCN hGN
  rw [hclN] at hcl
  rcases snoc_split hcl with ⟨hLc, hc⟩ | ⟨R', hclM⟩
  · -- the frame of `q`
    obtain ⟨hP, -, -⟩ := hQf n hn hlow σ hCN hGN
    rw [hLc, hc, hvr]
    refine ⟨hP, fun s y c' _ _ hL _ => ?_⟩
    exact absurd (List.map_eq_nil_iff.mp hL) hclne
  · -- a frame of `M`
    rcases (CL M r).eq_nil_or_concat with hnil | ⟨Lc0, c0, hT⟩
    · exact absurd hnil hclne
    rw [List.concat_eq_append] at hT
    obtain ⟨hpre, hlast⟩ := hkids Lc0 c0 hT
    obtain ⟨hrel, hvch⟩ := hSh n hn σ hCN hGN Lc0 c0 hT
    have hc0CL : c0 ∈ CL M r := by rw [hT]; simp
    have hc0M : c0 < M.length := (mem_children (cl_mem_children hc0CL)).2
    have hlN : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
    have hnL : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
    have hc0N : c0 < (G2 M r L n).length := by rw [hlN]; omega
    have hotc : isOT (σ.o c0) = true := hGN.ot_o c0 hc0N
    have h1 := m_frames (Q := G.QT2P) hvr hT hpre (fun h => by
        rcases hrel with he | hl
        · rw [he]; exact h
        · exact G.qT2P_low _ _ _ _ h hl hotc)
      (fun Lc c R h => G.clField_qT2P I.cons I.fo C.I.ph r hrM Lc c R h) Lc c R' hclM
    have h2 := m_frames (Q := G.QT2F) hvr hT hpre (fun h => by
        rcases hrel with he | hl
        · rw [he]; exact h
        · exact G.qT2F_low _ _ _ _ h hl hotc)
      (fun Lc c R h => G.clField_qT2F I.cons I.fo C.I.fc3 r hrM Lc c R h) Lc c R' hclM
    exact ⟨h1.2, h2.2⟩

/-- **C2: the VSmallF/FrameClosed seed frames of `r`** from `T2C2Kids`, `C2LastShape` and `C2QFrame`. -/
theorem seedFr_QVF_C2 : SeedFr QVF M r L r := by
  have I : Inv3W M ρ rk := coreW C.S C.I
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hrM : r < M.length := by omega
  have hpq := par0_q_t2 hM hS I hlen hr hq hqr
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hclne : CL M r ≠ [] := by
    have hq' : par M 0 (r + L) = some (r + (q - r)) := by rw [show r + (q - r) = q by omega]; exact hq
    have hpq' : par M 0 (r + (q - r)) = some r := by rw [show r + (q - r) = q by omega]; exact hpq
    exact (t2_qn_struct hX hJ hlen hr hq' (by omega) hpq').2.2.2.2
  intro n hn hlow σ hCN hGN Lc c R hcl
  obtain ⟨hclN, hvr, hkids⟩ := hK n hn σ hCN hGN
  have hlN : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
  have hnL : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
  rw [hclN] at hcl
  rcases snoc_split hcl with ⟨hLc, hc⟩ | ⟨R', hclM⟩
  · -- the frame of `q`
    obtain ⟨-, hV, hF⟩ := hQf n hn hlow σ hCN hGN
    rw [hLc, hc, hvr]
    exact ⟨hV, hGN.ot_o q (by rw [hlN]; omega), hF⟩
  · -- a frame of `M`
    rcases (CL M r).eq_nil_or_concat with hnil | ⟨Lc0, c0, hT⟩
    · exact absurd hnil hclne
    rw [List.concat_eq_append] at hT
    obtain ⟨hpre, hlast⟩ := hkids Lc0 c0 hT
    obtain ⟨hrel, hvch⟩ := hSh n hn σ hCN hGN Lc0 c0 hT
    have hc0CL : c0 ∈ CL M r := by rw [hT]; simp
    have hc0M : c0 < M.length := (mem_children (cl_mem_children hc0CL)).2
    have hc0N : c0 < (G2 M r L n).length := by rw [hlN]; omega
    have hotc : isOT (σ.o c0) = true := hGN.ot_o c0 hc0N
    obtain ⟨yM, hyM⟩ := o_form I.cons I.good hc0M
    -- a changed subscript forces the argument `0` in `M[n]`
    have hss : ∀ s y s' y', ρ.o c0 = psi s y z → σ.o c0 = psi s' y' z → s' ≠ s → y' = z := by
      intro s y s' y' hsy hs'y' hne
      by_contra hy'
      obtain ⟨y1, hy1, -⟩ := hlast s' y' hs'y' hy'
      rw [hsy] at hy1
      simp only [psi.injEq] at hy1
      exact hne hy1.1.symm
    have hV := m_frames (Q := QVSF) hvr hT hpre (fun h => by
        intro s y hsy g hg
        obtain ⟨yN, hyN⟩ := o_form hCN hGN hc0N
        rw [hsy] at hyN
        simp only [psi.injEq] at hyN
        have hsv := hyN.1
        by_cases hvc : σ.v c0 = ρ.v c0
        · rw [hsv, hvc] at hg ⊢
          exact h (ρ.v c0) yM hyM g hg
        · obtain ⟨hoM, hlv⟩ := hvch hvc
          rw [hsv] at hg ⊢
          obtain ⟨hsM, hpM⟩ := cl_vals I.cons I.good hrM
          have hpM0 := hpM
          rw [hT, List.map_append, List.map_singleton] at hsM hpM
          have hp1 := List.pairwise_append.mp hpM
          have hLs := sumN_dec (Lc0.map ρ.o) (fun t ht => hsM t (List.mem_append_left _ ht)) hp1.1
          have hBc : ∀ q ∈ summands (spArg (ρ.v r) z (sumN (Lc0.map ρ.o))), psi (ρ.v c0) z z ≤ q := by
            apply spArg_summands_ge ⟨_, _, rfl⟩ (sumN (Lc0.map ρ.o)) z hLs.1
            · rw [hLs.2]; intro q hq; rw [← hoM]; exact hp1.2.2 q hq _ (by simp)
            · simp [summands]
          have hot0 : isOT (psi (ρ.v r) (step (ρ.v r) (spArg (ρ.v r) z (sumN (Lc0.map ρ.o))) (ρ.v c0) z z) z)
              = true := by
            have hfm := o_last_form I.cons hrM (I.good.ot_v r hrM) hT (fun d hd => single_o I.cons I.good
              (mem_children (cl_mem_children hd)).2) hpM0 hoM
            rw [← hfm]
            exact I.good.ot_o r hrM
          exact vs_changed_bound (hGN.ot_v c0 hc0N) hlv hBc (h (ρ.v c0) z hoM) hot0 g hg)
      (fun Lc c R h => clField_of_vsmallF I.cons I.good I.vs r hrM Lc c R h) Lc c R' hclM
    have hF := m_frames (Q := QFCo) hvr hT hpre (fun h => by
        rcases hrel with he | hl
        · rw [he]; exact h
        · exact qFCo_low _ _ _ _ h hl hotc ⟨_, _, hyM⟩ hss)
      (fun Lc c R h => clField_QFCo I.good I.fc r hrM Lc c R h) Lc c R' hclM
    exact ⟨hV, hF⟩

end

#print axioms seedFr_QPF_C2
#print axioms seedFr_QVF_C2

/-! ## `C2LastShape` from the engine below `x` -/

/-- **C2, the subscript of `c₀`**: `v(c₀)` in `M[n]` is equal to, or `◁`, `v(c₀)` in `M`.  It holds from
`T2BelowAtV3U2` (`c2LastV_holds`). -/
def C2LastV (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∀ Lc0 c0, CL M r = Lc0 ++ [c0] → LhdE (σ.v c0) (ρ.v c0)

/-- **The frame shape of a column before `x` off the seed columns**, from `T2BelowAtV3U2` (the engine below `x`,
`t2BelowXS_V3U`) with `Good3` of `M[n]` given. -/
theorem frameShape_below {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hB : T2BelowAtV3U2 M ρ)
    {r L : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {i : Nat} (hi : i < r + L) (hns : ¬ T2SeedCol M r L i) : FrameShapeXU M (G2 M r L n) ρ σ i := by
  have hM := C.std
  have hS := C.ne
  have I : Inv3W M ρ rk := coreW C.S C.I
  have hBU := t2BelowAtV3U_of C hz h2 hB
  have hD := C.drop (len2_of_t2 C hz h2)
  have hGall := good3_expand_t2V3 hM hS I hD hz h2 (t2BelowXE_V3U hBU hM hS I hD hz h2)
    (t2CopyResV3 hM hS I hz h2)
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hlen2 : 2 ≤ M.length := by omega
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  have hexp : ∀ m, expand M m = G2 M r L m := by
    intro m
    have h := expand_eq_gexp M m hlen2 hzT (by rw [h2, show M.length - 1 = r + L by omega]; exact hr)
    rw [h2, show M.length - 1 = r + L by omega] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  have hXS := t2BelowXS_V3U hBU hM hS I hD hz h2 hlen hr n hn
    (fun m h1 _ τ hτ => by
      have := hGall m h1 τ (by rw [hexp m]; exact hτ)
      rwa [hexp m] at this)
    σ hCN (fun j _ hjN => ⟨hGN.ot_o j hjN, hGN.ot_v j hjN⟩) i hi
  exact hXS.2.2.2.1 hns

/-- **`C2LastShape` from `C2LastV`** and the engine below `x` (`T2BelowAtV3U2`): `c₀` is not a seed column, so its
frame has a shape against `M` (`FrameShapeXU`). With the same subscript the value of `c₀` goes down by `◁`
(`o_frame_lhdS`) or stays; a changed subscript is possible only when `c₀` has no counted child in `M` and `M[n]`. -/
theorem c2LastShape_of_v {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hB : T2BelowAtV3U2 M ρ)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hV : C2LastV M ρ r L q) : C2LastShape M ρ r L q := by
  have hM := C.std
  have hS := C.ne
  have I : Inv3W M ρ rk := coreW C.S C.I
  intro n hn σ hCN hGN Lc0 c0 hT
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hpq := par0_q_t2 hM hS I hlen hr hq hqr
  have hc0CL : c0 ∈ CL M r := by rw [hT]; simp
  have hc0c := cl_mem_children hc0CL
  have hpc0 : par M 0 c0 = some r := (mem_children_iff.mp hc0c).2
  have hrc0 : r < c0 := par_lt M 0 _ _ hpc0
  have hc0M : c0 < M.length := (mem_children hc0c).2
  have hc0q : c0 ≠ q := fun e => hncl ⟨Lc0, by rw [← e]; exact hT⟩
  have hc0x : c0 < r + L := by
    have : c0 ≠ r + L := by
      intro e; rw [e, hq] at hpc0; exact hqr (Option.some.inj hpc0)
    omega
  have hlN : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
  have hnL : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
  have hc0N : c0 < (G2 M r L n).length := by rw [hlN]; omega
  have hns : ¬ T2SeedCol M r L c0 := by
    rintro ((⟨hq', hc⟩ | ⟨q', hq', hq'r, hpq'⟩) | ⟨q', hq', hq'r, hc⟩)
    · omega
    · have hqq : q' = q := by rw [hq] at hq'; exact (Option.some.inj hq').symm
      rw [hqq, hpq] at hpq'
      have := Option.some.inj hpq'
      omega
    · have hqq : q' = q := by rw [hq] at hq'; exact (Option.some.inj hq').symm
      exact hc0q (by rw [hc, hqq])
  have hsh := frameShape_below C hz h2 hB hlen hr hn hCN hGN hc0x hns
  have hvrel := hV n hn σ hCN hGN Lc0 c0 hT
  have hcase : (σ.v c0 = ρ.v c0 ∧ LhdE (σ.o c0) (ρ.o c0)) ∨
      (CL (G2 M r L n) c0 = [] ∧ CL M c0 = []) := by
    rcases hsh with ((⟨hv, hcl, hsame⟩ | ⟨hv, Lc, c, hclM, hclN, hsame, hl, hot, hchv, hchM⟩ | ⟨hN, hM0⟩) |
        ⟨hv, Lc, c, hclM, hclN, hsame, hoN, hoM, hVl, hOl, hoi⟩) |
        ⟨hv, Lc, c, V, hclM, hclN, hsame, hoN, hoM, hVl, hOl, hsm, hoi⟩
    · left
      refine ⟨hv, Or.inl ?_⟩
      rw [o_cl_eq hCN hGN hc0N, o_cl_eq I.cons I.good hc0M, hv, hcl, List.map_congr_left hsame]
    · left
      refine ⟨hv, Or.inr ?_⟩
      have hcCL : c ∈ CL M c0 := by rw [hclM]; simp
      have hcch := cl_mem_children hcCL
      have hcM : c < M.length := (mem_children hcch).2
      have hpc : par M 0 c = some c0 := (mem_children_iff.mp hcch).2
      have hc0c' : c0 < c := par_lt M 0 _ _ hpc
      have hcx : c < r + L := by
        have : c ≠ r + L := by
          intro e; rw [e, hq] at hpc; exact hc0q (Option.some.inj hpc).symm
        omega
      have hcr : c ≠ r := by omega
      have hcq : c ≠ q := by
        intro e; rw [e, hpq] at hpc
        have := Option.some.inj hpc
        omega
      have hcN : c < (G2 M r L n).length := by rw [hlN]; omega
      have hclc : CL (G2 M r L n) c = CL M c := C_cl_eq hM hS I hz h2 hlen hr hq hqr hn hcx hcr hcq
      refine o_frame_lhdS I.cons I.good I.fc hCN hc0M hc0N hv hclN hclM hsame
        (fun d hd => single_o hCN hGN (mem_children (cl_mem_children hd)).2) hl ?_ ?_
        (cl_vals hCN hGN hc0N).2
      · intro s hs0
        have hnil : CL M c = [] := by
          by_contra hne
          have hlt := arg_lt_of_cl I.cons I.good hcM hne
          rw [o_cl_eq I.cons I.good hcM] at hs0
          simp only [psi.injEq] at hs0
          rw [hs0.2.1] at hlt; exact lt_irrefl' _ hlt
        exact ⟨σ.v c, o_of_no_counted hCN hcN (hGN.ot_v c hcN)
          (no_cnt_of_cl_nil (by rw [hclc]; exact hnil))⟩
      · intro s y s' y' hsy hs'y' hy'
        by_cases hvc : σ.v c = ρ.v c
        · obtain ⟨y0, hy0⟩ := o_form I.cons I.good hcM
          obtain ⟨y1, hy1⟩ := o_form hCN hGN hcN
          rw [hsy] at hy0; rw [hs'y'] at hy1
          simp only [psi.injEq] at hy0 hy1
          rw [hy1.1, hy0.1, hvc]
        · have h := hchv hvc
          rw [hs'y'] at h
          simp only [psi.injEq] at h
          exact absurd h.2.1 hy'
    · right; exact ⟨hN, hM0⟩
    · left; exact ⟨hv, Or.inr hoi⟩
    · left; exact ⟨hv, Or.inr hoi⟩
  rcases hcase with ⟨hv, hrel⟩ | ⟨hN, hM0⟩
  · exact ⟨hrel, fun hne => absurd hv hne⟩
  · have hoM : ρ.o c0 = psi (ρ.v c0) z z :=
      o_of_no_counted I.cons hc0M (I.good.ot_v c0 hc0M) (no_cnt_of_cl_nil hM0)
    have hoN : σ.o c0 = psi (σ.v c0) z z :=
      o_of_no_counted hCN hc0N (hGN.ot_v c0 hc0N) (no_cnt_of_cl_nil hN)
    rcases hvrel with he | hl
    · exact ⟨Or.inl (by rw [hoN, hoM, he]), fun hne => absurd he hne⟩
    · exact ⟨Or.inr (by rw [hoN, hoM]; exact lhd_psi_sub hl), fun _ => ⟨hoM, hl⟩⟩

#print axioms c2LastShape_of_v

/-! ## `C2LastV`: the subscript of `c₀` -/

/-- **The bump terms of a column before `x` off the `v`-seed columns, and the absorption input**, from
`T2BelowAtV3U2` (the engine below `x`) with `Good3` of `M[n]` given. -/
theorem bumpInfo_below {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hB : T2BelowAtV3U2 M ρ)
    {r L : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ) :
    (∀ i, i < r + L → ¬ T2VSeedCol M r L i → entry M 1 i ≠ 0 → entry M 2 i ≠ 0 →
      BumpInfo M (G2 M r L n) ρ σ i) ∧ AbsWNxU M (G2 M r L n) (r + L) ρ σ := by
  have hM := C.std
  have hS := C.ne
  have I : Inv3W M ρ rk := coreW C.S C.I
  have hBU := t2BelowAtV3U_of C hz h2 hB
  have hD := C.drop (len2_of_t2 C hz h2)
  have hGall := good3_expand_t2V3 hM hS I hD hz h2 (t2BelowXE_V3U hBU hM hS I hD hz h2)
    (t2CopyResV3 hM hS I hz h2)
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hlen2 : 2 ≤ M.length := by omega
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  have hexp : ∀ m, expand M m = G2 M r L m := by
    intro m
    have h := expand_eq_gexp M m hlen2 hzT (by rw [h2, show M.length - 1 = r + L by omega]; exact hr)
    rw [h2, show M.length - 1 = r + L by omega] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  have hlow : ∀ m, 1 ≤ m → m < n → ∀ τ, Cons (G2 M r L m) τ → Good3 (G2 M r L m) τ := by
    intro m h1 _ τ hτ
    have := hGall m h1 τ (by rw [hexp m]; exact hτ)
    rwa [hexp m] at this
  refine ⟨fun i hi hnv he1 he2 => ?_, ?_⟩
  · exact (t2BelowXS_V3U hBU hM hS I hD hz h2 hlen hr n hn hlow σ hCN
      (fun j _ hjN => ⟨hGN.ot_o j hjN, hGN.ot_v j hjN⟩) i hi).2.2.2.2.2 hnv he1 he2
  · exact (hBU r L hlen hr n hn hlow σ hCN (fun b j _ hjN => by
      cases b
      · exact hGN.ot_v j hjN
      · exact hGN.ot_o j hjN)).2.2.2.1

/-- A later sibling is not larger than an earlier one. -/
theorem sib_le_lt {M : Mat} (hSD : SibDec M) {p a b : Nat} (ha : a ∈ children M p) (hb : b ∈ children M p)
    (hab : a < b) : colLe (col M b) (col M a) := by
  obtain ⟨l₁, l₂, h⟩ := List.append_of_mem ha
  have hs := children_sorted M p
  rw [h] at hs hb
  have hb' : b ∈ l₂ := by
    rcases List.mem_append.mp hb with h1 | h1
    · have := (List.pairwise_append.mp hs).2.2 b h1 a (by simp)
      omega
    · rcases List.mem_cons.mp h1 with h2 | h2
      · omega
      · exact h2
  exact sib_le hSD l₂ l₁ a h b hb'

/-- `ψ_{s'}(0) ◁ ψ_s(y)` with `s' < s` gives `s' ◁ s` (the converse of `lhd_psi_sub`). -/
theorem lhd_sub_of_psi {s' s y : T} (hs' : isOT s' = true) (hl : Lhd z (psi s' z z) (psi s y z))
    (hss : s' < s) : Lhd z s' s := by
  refine ⟨hss, fun u c h1 h2 => ?_⟩
  have hC1 : psi s' z z < psi c z z := psi_lt_psi_z_iff.mpr (Or.inl h1)
  have hC2 : psi c z z ≤ psi s y z := psi_le_psi_z h2
  intro g hg
  by_cases hu : s' < u
  · rw [comps_nil_of_lt hs' hu] at hg; simp at hg
  · have hg' : g ∈ comps u (psi s' z z) := by rw [comps_psi_z_of_ge hu]; simp [hg]
    obtain ⟨d, hd, hgd⟩ := hl.2 u (psi c z z) hC1 hC2 g hg'
    have hcu : ¬ c < u := fun h => hu (lt_trans h1 h)
    rw [comps_psi_z_of_ge hcu] at hd
    rcases List.mem_append.mp hd with hd | hd
    · rcases List.mem_cons.mp hd with hd | hd
      · exact ⟨d, List.mem_append_right _ (by rw [hd]; simp [Gc]), hgd⟩
      · rcases List.mem_append.mp hd with hd | hd
        · simp [comps] at hd
        · exact ⟨d, List.mem_append_left _ hd, hgd⟩
    · exact ⟨d, List.mem_append_right _ hd, hgd⟩

/-- **`C2LastV` holds** from `T2BelowAtV3U2`: `P₁(c₀) = r` (siblings do not increase, and row 1 of `q` is larger than
row 1 of `r`), and `v(r)` is the same in `M[n]` (`C_root`).
- Row 2 of `c₀` is `0`: `c₀` upgrades to nothing, and `v(c₀) = v(r) + 1` in `M` and `M[n]`.
- Row 2 of `c₀` is `1`: by `BumpInfo` the bump terms are the same, or the last child of the last bump child goes down
  by `◁`; then `v_bump_lhdW` applies, with the absorption `AbsAt` at `c₀` (the two bad shapes of `AbsWNxU` are
  impossible at `c₀`: `CL N r` ends with `q`, and `r` counts `c₀`). -/
theorem c2LastV_holds {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hB : T2BelowAtV3U2 M ρ)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q]) :
    C2LastV M ρ r L q := by
  have hM := C.std
  have hS := C.ne
  have I : Inv3W M ρ rk := coreW C.S C.I
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  intro n hn σ hCN hGN Lc0 c0 hT
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hL0 : 0 < L := by omega
  have hrM : r < M.length := by omega
  have hpq := par0_q_t2 hM hS I hlen hr hq hqr
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hc0CL : c0 ∈ CL M r := by rw [hT]; simp
  have hc0c := cl_mem_children hc0CL
  have hpc0 : par M 0 c0 = some r := (mem_children_iff.mp hc0c).2
  have hrc0 : r < c0 := par_lt M 0 _ _ hpc0
  have hc0M : c0 < M.length := (mem_children hc0c).2
  have hc0q : c0 ≠ q := fun e => hncl ⟨Lc0, by rw [← e]; exact hT⟩
  have hxr : r + L ∉ children M r := by
    intro hc
    have hp := (mem_children_iff.mp hc).2
    rw [hq] at hp
    exact hqr (Option.some.inj hp)
  have hmax : ∀ d ∈ children M r, d ≤ q := by
    intro d hd
    by_contra hlt
    have hdM := (mem_children hd).2
    have hdx : d ≠ r + L := fun heq => hxr (heq ▸ hd)
    have hpd := (mem_children_iff.mp hd).2
    have h1 := ((par0_spec M).mp hpd).2.2 q (by omega) (by omega)
    have h2' := ((par0_spec M).mp hq).2.1
    have h3 := ((par0_spec M).mp hq).2.2 d (by omega) (by omega)
    omega
  have hc0ltq : c0 < q := lt_of_le_of_ne (hmax c0 hc0c) hc0q
  have hc0x : c0 < r + L := by omega
  have hlN : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
  have hnL : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
  have hc0N : c0 < (G2 M r L n).length := by rw [hlN]; omega
  have hm1 : 1 ≤ n := by omega
  obtain ⟨hvr, hclN'⟩ := C_root hM hS I hz h2 hlen hr hq hqr hn hCN
  have hclN := hclN' hncl
  obtain ⟨he2r, h1lt⟩ := par2_facts I.z2 (show r + L < M.length by omega) hr
  -- `x` is the bump child of `q`
  have hq' : par M 0 (r + L) = some (r + (q - r)) := by rw [show r + (q - r) = q by omega]; exact hq
  have hpq' : par M 0 (r + (q - r)) = some r := by rw [show r + (q - r) = q by omega]; exact hpq
  obtain ⟨Txb, -, -, -, -⟩ := t2_qn_struct hX hJ hlen hr hq' (by omega) hpq'
  have hxb : col M (r + L) = bump M q := by rwa [show r + (q - r) = q by omega] at Txb
  -- `P₁(c₀) = r`
  have hqc : q ∈ children M r := mem_children_iff.mpr ⟨by omega, hpq⟩
  have hle := sib_le_lt I.sd hc0c hqc hc0ltq
  have he0q := I.r0p q r hpq
  have he0c := I.r0p c0 r hpc0
  have he1x : entry M 1 (r + L) = entry M 1 q :=
    e1_of_col (show col M (r + L) = (entry M 0 q + 1, entry M 1 q, 1) from hxb)
  have he1c : entry M 1 r < entry M 1 c0 := by
    have a0 : entry M 0 q = (col M q).1 := rfl
    have a1 : entry M 1 q = (col M q).2.1 := rfl
    have b0 : entry M 0 c0 = (col M c0).1 := rfl
    have b1 : entry M 1 c0 = (col M c0).2.1 := rfl
    unfold colLe at hle
    omega
  have hp1 : par M 1 c0 = some r := by
    show climb (par M 0) (fun q => decide (entry M 1 q < entry M 1 c0)) (c0 + 1) (par M 0 c0) = some r
    rw [hpc0]
    simp [climb, he1c]
  have hp1N : par (G2 M r L n) 1 c0 = some r := by
    rw [par_gexp_pre hlen hm1 1 hc0x]; exact hp1
  have hV : vOpt σ (par (G2 M r L n) 1 c0) = vOpt ρ (par M 1 c0) := by
    rw [hp1N, hp1]; exact hvr
  have he1N : entry (G2 M r L n) 1 c0 = entry M 1 c0 := entry_gexp_pre hlen hm1 1 hc0x
  have he2N : entry (G2 M r L n) 2 c0 = entry M 2 c0 := entry_gexp_pre hlen hm1 2 hc0x
  have h1 : entry M 1 c0 ≠ 0 := by omega
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  have he0lt := anc0_e0_lt hA (by omega)
  have hd0e : entry M 0 (r + L) = entry M 0 r + (entry M 0 (r + L) - entry M 0 r) := by omega
  have hqp : q - r < L := by omega
  have hchN : ∀ i, i < r + L → children (G2 M r L n) i = children M i :=
    fun i hi => children_N2Q hlen hL0 hA hq' hqp hd0e hm1 hn hi
  by_cases h2c : entry M 2 c0 = 0
  · -- row 2 of `c₀` is `0`: no upgrade, `v(c₀) = v(r) + 1`
    left
    have hnu : upg M (r + L - 1) ≠ some (r + L) := fun h =>
      upg_not_x hlen hA hq' Txb I.be h (le_refl _) (by omega)
    have hupgN : upg (G2 M r L n) c0 = upg M c0 :=
      upg_NQ hlen hL0 hA hq' hqp hd0e hn he2r hnu hc0x
    have hnone : upg M c0 = none := by
      cases hu : upg M c0 with
      | none => rfl
      | some k =>
        exfalso
        obtain ⟨m, hm1', hmk, hcol, hcase⟩ := upg_spec hu
        rw [hp1] at hm1'
        have hmr : m = r := (Option.some.inj hm1').symm
        rw [hmr] at hmk hcol
        have hrk : r < k := par_lt M 1 _ _ hmk
        rcases hcase with hk | ⟨hAk, hkc⟩
        · -- the next column would be a larger sibling
          have hkM : k < M.length := by have := upg_lt_len hu; omega
          have he0k := e0_of_col hcol
          have he1k := e1_of_col hcol
          have he2k := e2_of_col hcol
          have hpk : par M 0 k = some r := by
            rw [par0_spec]
            refine ⟨hrk, by omega, fun j hj1 hj2 => ?_⟩
            rcases Nat.lt_or_ge j c0 with hj | hj
            · have := ((par0_spec M).mp hpc0).2.2 j hj1 hj
              omega
            · have : j = c0 := by omega
              rw [this]; omega
          have hkc : k ∈ children M r := mem_children_iff.mpr ⟨hkM, hpk⟩
          have hle2 := sib_le_lt I.sd hc0c hkc (by omega)
          have a0 : entry M 0 k = (col M k).1 := rfl
          have a1 : entry M 1 k = (col M k).2.1 := rfl
          have a2 : entry M 2 k = (col M k).2.2 := rfl
          have b0 : entry M 0 c0 = (col M c0).1 := rfl
          have b1 : entry M 1 c0 = (col M c0).2.1 := rfl
          have b2 : entry M 2 c0 = (col M c0).2.2 := rfl
          unfold colLe at hle2
          omega
        · -- a proper ancestor of `c₀` is at most `r`
          have := (anc0_par hAk (by omega) hpc0).le
          omega
    rw [(hCN c0 hc0N).2, (I.cons c0 hc0M).2]
    unfold vRhs
    rw [if_neg (by rw [he1N]; exact h1), if_pos (by rw [he2N]; exact h2c), if_neg h1, if_pos h2c, hV,
      hupgN, hnone]
  · -- row 2 of `c₀` is `1`: bump type
    obtain ⟨hbump, habs⟩ := bumpInfo_below C hz h2 hB hlen hr hn hCN hGN
    have hnv : ¬ T2VSeedCol M r L c0 := by
      rintro (⟨q', hq'', hq'r, hc⟩ | ⟨hc, -⟩)
      · have hqq : q' = q := by rw [hq] at hq''; exact (Option.some.inj hq'').symm
        exact hc0q (by rw [hc, hqq])
      · omega
    have hinfo := hbump c0 hc0x hnv h1 h2c
    have hAbs : AbsAt M (G2 M r L n) ρ σ c0 := by
      rcases habs c0 hc0x h1 h2c with h | ⟨m, Lc, hp0, -, -, -, hclMm, hclNm, -⟩ |
          ⟨m, c, p, hp0, -, -, -, hnin, -⟩
      · exact h
      · exfalso
        rw [hpc0] at hp0
        have hmr : m = r := (Option.some.inj hp0).symm
        rw [hmr] at hclMm hclNm
        rw [hclN, hclMm] at hclNm
        have := congrArg List.length hclNm
        simp at this
      · exfalso
        rw [hpc0] at hp0
        have hmr : m = r := (Option.some.inj hp0).symm
        rw [hmr] at hnin
        exact hnin hc0CL
    have hkidx : ∀ j, j ∈ children M c0 → j < r + L := by
      intro j hj
      have hjM := (mem_children hj).2
      have hpj := (mem_children_iff.mp hj).2
      have : j ≠ r + L := by
        intro e; rw [e, hq] at hpj; exact hc0q (Option.some.inj hpj).symm
      omega
    rcases hinfo with hsame | ⟨Lb, Kb, j, k, hch, hchN', hjb, hjbN, hchj, hchjN, hKb, hbL, -, hlk, hotk⟩
    · -- the bump terms are the same
      left
      have hbt : ∀ j ∈ children M c0, bumpTerm (G2 M r L n) σ c0 j = bumpTerm M ρ c0 j := by
        intro j hj
        have hjx := hkidx j hj
        have hbN : bump (G2 M r L n) c0 = bump M c0 := by
          unfold bump; rw [entry_gexp_pre hlen hm1 0 hc0x, entry_gexp_pre hlen hm1 1 hc0x]
        unfold bumpTerm
        rw [col_gexp_pre hlen hm1 hjx, hbN]
        by_cases hjb : col M j = bump M c0
        · rw [if_pos hjb, if_pos hjb, hchN j hjx, List.map_congr_left (fun k hk => hsame j hj hjb k hk)]
        · rw [if_neg hjb, if_neg hjb]
      rw [(hCN c0 hc0N).2, (I.cons c0 hc0M).2]
      unfold vRhs
      rw [if_neg (by rw [he1N]; exact h1), if_neg (by rw [he2N]; exact h2c), if_neg h1, if_neg h2c, hV,
        hchN c0 hc0x, List.map_congr_left hbt]
    · -- the last child of the last bump child goes down by `◁`
      right
      have hj : j ∈ children M c0 := by rw [hch]; simp
      have hk : k ∈ children M j := by rw [hchj]; simp
      have hkM : k < M.length := (mem_children hk).2
      have hkN : k < (G2 M r L n).length := by rw [hlN]; omega
      have hkx : k < r + L := by
        have hpk := (mem_children_iff.mp hk).2
        have hpj := (mem_children_iff.mp hj).2
        have : k ≠ r + L := by
          intro e; rw [e, hq] at hpk
          have hjq : q = j := Option.some.inj hpk
          rw [← hjq, hpq] at hpj
          have := Option.some.inj hpj
          omega
        omega
      have hKv : Kb.map σ.o = Kb.map ρ.o := List.map_congr_left hKb
      have hbjM : bumpTerm M ρ c0 j = omega (sumN (Kb.map ρ.o ++ [ρ.o k])) := by
        unfold bumpTerm; rw [if_pos hjb, hchj, List.map_append, List.map_singleton]
      have hbjN : bumpTerm (G2 M r L n) σ c0 j = omega (sumN (Kb.map ρ.o ++ [σ.o k])) := by
        unfold bumpTerm; rw [if_pos hjbN, hchjN, List.map_append, List.map_singleton, hKv]
      have hdec := I.kd c0 h1 h2c j hj hjb
      rw [hchj, List.map_append, List.map_singleton] at hdec
      have hsK : ∀ u ∈ Kb.map ρ.o, Single u := fun u hu => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hu
        exact single_o I.cons I.good (mem_children (show d ∈ children M j by rw [hchj]; simp [hd])).2
      have hk0S : Single (σ.o k) := ⟨hotk, o_psi_form hCN hkN⟩
      have hform : (∃ s y y', ρ.o k = psi s y z ∧ σ.o k = psi s y' z) ∨
          (∃ w' w Y, σ.o k = psi w' z z ∧ ρ.o k = psi w Y z ∧ LhdE w' w ∧ one ≤ w') := by
        obtain ⟨y1, hy1⟩ := o_form I.cons I.good hkM
        obtain ⟨y0, hy0⟩ := o_form hCN hGN hkN
        by_cases hvk : σ.v k = ρ.v k
        · exact Or.inl ⟨_, _, _, hy1, by rw [hy0, hvk]⟩
        · right
          have hl' := hlk
          rw [hy0, hy1] at hl'
          have hss : σ.v k < ρ.v k := by
            rcases psi_lt_psi_z_iff.mp hl'.1 with h | ⟨h, -⟩
            · exact h
            · exact absurd h hvk
          have hy0z : y0 = z := G.lhd_sub_drop hl' hss (hGN.ot_v k hkN)
          rw [hy0z] at hy0 hl'
          have hlv : Lhd z (σ.v k) (ρ.v k) := lhd_sub_of_psi (hGN.ot_v k hkN) hl' hss
          have he1k : entry M 1 k ≠ 0 := by
            intro he; apply hvk
            rw [v_z_of_e1 I.cons hkM he,
              v_z_of_e1 hCN hkN (by rw [entry_gexp_pre hlen hm1 1 hkx]; exact he)]
          have hv0 : σ.v k ≠ z :=
            v_ne_z_of_e1 hCN hkN (by rw [entry_gexp_pre hlen hm1 1 hkx]; exact he1k)
          exact ⟨_, _, _, hy0, hy1, Or.inr hlv, one_le_of_ne_z hv0⟩
      obtain ⟨hS', hlt, hG'ot⟩ := g_brel hsK hdec (single_o I.cons I.good hkM) hk0S hlk hform
      have hGot : isOT (sumN (Kb.map ρ.o ++ [ρ.o k])) = true := isOT_sumN _ (fun u hu => by
        rcases List.mem_append.mp hu with h | h
        · exact (hsK u h).1
        · simp at h; rw [h]; exact I.good.ot_o k hkM)
      exact v_bump_lhdW I.cons I.good hCN hc0M hc0N h1 h2c he1N he2N hV hch hchN' hbL hbjM hbjN hGot hG'ot
        hS' hlt I.td hAbs

#print axioms c2LastV_holds

/-- **`C2LastShape` holds** from `T2BelowAtV3U2`. -/
theorem c2LastShape_holds {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hB : T2BelowAtV3U2 M ρ)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q]) :
    C2LastShape M ρ r L q :=
  c2LastShape_of_v C hz h2 hB hlen hr hq hqr hncl (c2LastV_holds C hz h2 hB hlen hr hq hqr hncl)

#print axioms c2LastShape_holds

/-! ## The rewriting frame of `c₀` with an unchanged high part -/

/-- **A rewriting frame whose high part does not change**: when the frame of the old child `ψ_s(y)` rewrites and
the new child `ψ_{s'}(y')` (equal to, or `◁`, the old one) has the same high part at `Ω_{s+1}`, the state after the
new child is equal to, or `◁`, the state after the old one. -/
theorem lhdE_step_same_hi {a B s y s' y' : T}
    (hc : isOT (psi s y z) = true) (hc' : isOT (psi s' y' z) = true)
    (hrel : LhdE (psi s' y' z) (psi s y z))
    (hBc : ∀ q ∈ summands B, psi s y z ≤ q)
    (ht : lt B y = true ∧ lt (psi a z z) (psi s y z) = true)
    (hhi : (split y' (psi (succ s) z z)).1 = (split y (psi (succ s) z z)).1) :
    LhdE (step a B s' y' z) (step a B s y z) := by
  rcases hrel with he | hl
  · simp only [psi.injEq] at he
    rw [he.1, he.2.1]; exact Or.inl rfl
  have hyz : y ≠ z := ne_z_of_lt ht.1
  have hsplit := split_app (psi (succ s) z z) y
  have hBhi : B ≤ (split y (psi (succ s) z z)).1 := B_le_hi hc ht.1 hBc
  have hM : step a B s y z = app (split y (psi (succ s) z z)).1
      (if (split y (psi (succ s) z z)).2 = z then z else psi s y z) := by
    unfold step; rw [if_pos ht, H_eq hc]
  -- the state `0` and high part `0`: both states are the children
  have hzero : y' = z → LhdE (step a B s' y' z) (step a B s y z) := by
    intro hy'z
    subst hy'z
    have hhiz : (split y (psi (succ s) z z)).1 = z := by rw [← hhi]; rfl
    have hBz : B = z := by
      rw [hhiz] at hBhi
      rcases (le_iff _ _).mp hBhi with h | h
      · exact absurd h (T.not_lt_z _)
      · exact h
    have hloy : (split y (psi (succ s) z z)).2 = y := by
      rw [hhiz] at hsplit; exact hsplit
    have hN : step a z s' z z = psi s' z z := by
      unfold step; rw [if_neg (fun h => T.not_lt_z _ h.1)]; rfl
    rw [hM, hhiz, hloy, if_neg hyz, hBz, hN]
    exact Or.inr hl
  rcases psi_lt_psi_z_iff.mp hl.1 with hss | ⟨hss, hyy⟩
  · -- the subscript goes down: `y' = 0`
    exact hzero (G.lhd_sub_drop hl hss (isOT_sub hc'))
  · subst hss
    by_cases hy'z : y' = z
    · exact hzero hy'z
    have hsplit' := split_app (psi (succ s') z z) y'
    rw [hhi] at hsplit'
    by_cases ht' : lt B y' = true ∧ lt (psi a z z) (psi s' y' z) = true
    · -- both rewrite
      have hN : step a B s' y' z = app (split y' (psi (succ s') z z)).1
          (if (split y' (psi (succ s') z z)).2 = z then z else psi s' y' z) := by
        unfold step; rw [if_pos ht', H_eq hc']
      rw [hN, hM, hhi]
      by_cases hlo' : (split y' (psi (succ s') z z)).2 = z
      · rw [if_pos hlo', app_z_right]; exact lhdE_prefix _ _
      · have hlo : (split y (psi (succ s') z z)).2 ≠ z := by
          intro h0
          rw [h0, app_z_right] at hsplit
          have h1 : (split y (psi (succ s') z z)).1 < y' := by
            have := app_lt_app_left (split y (psi (succ s') z z)).1 (G.lt_z_of_ne hlo')
            rw [app_z_right, hsplit'] at this
            exact this
          rw [hsplit] at h1
          exact lt_irrefl' _ (lt_trans h1 hyy)
        rw [if_neg hlo', if_neg hlo]
        exact lhdE_app _ (Or.inr hl)
    · -- only the old child rewrites: then `B = hi = y'`
      have hN : step a B s' y' z = app B (psi s' y' z) :=
        step_eq_app_of_not (fun r hr => le_trans (le_of_lt hl.1) (hBc r hr)) ht'
      have hOm : lt (psi a z z) (psi s' y' z) = true := by
        rcases psi_lt_psi_z_iff.mp ht.2 with h | ⟨h, -⟩
        · exact psi_lt_psi_z_iff.mpr (Or.inl h)
        · exact psi_lt_psi_z_iff.mpr (Or.inr ⟨h, G.lt_z_of_ne hy'z⟩)
      have hBy' : ¬ B < y' := fun h => ht' ⟨h, hOm⟩
      have hle1 : (split y (psi (succ s') z z)).1 ≤ y' := by
        have := le_app_self (split y (psi (succ s') z z)).1 (split y' (psi (succ s') z z)).2
        rwa [hsplit'] at this
      have hBeq : B = (split y (psi (succ s') z z)).1 :=
        le_antisymm hBhi (le_trans hle1 (not_lt.mp hBy'))
      have hlo : (split y (psi (succ s') z z)).2 ≠ z := by
        intro h0
        rw [h0, app_z_right] at hsplit
        rw [hBeq, hsplit] at ht
        exact lt_irrefl' _ ht.1
      rw [hN, hM, if_neg hlo, ← hBeq]
      exact lhdE_app _ (Or.inr hl)

#print axioms lhdE_step_same_hi

/-- **Residual (C2, a rewriting frame of `c₀` whose high part changes)**: `C2LastRw` restricted to the pairs where
the arguments of `o(c₀)` in `M[n]` and in `M` have different high parts at `Ω_{s+1}`. -/
def C2LastRwHi (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∀ Lc0 c0 s y s' y', CL M r = Lc0 ++ [c0] → ρ.o c0 = psi s y z → σ.o c0 = psi s' y' z →
      (lt (spArg (ρ.v r) z (sumN (Lc0.map ρ.o))) y = true ∧ lt (psi (ρ.v r) z z) (psi s y z) = true) →
      (split y' (psi (succ s) z z)).1 ≠ (split y (psi (succ s) z z)).1 →
      LhdE (step (ρ.v r) (spArg (ρ.v r) z (sumN (Lc0.map ρ.o))) s' y' z)
        (step (ρ.v r) (spArg (ρ.v r) z (sumN (Lc0.map ρ.o))) s y z)

/-- **`C2LastRw` from `C2LastShape` and `C2LastRwHi`**: with the same high part, `lhdE_step_same_hi`. -/
theorem c2LastRw_of_hi {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (I : Inv3W M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hSh : C2LastShape M ρ r L q) (hHi : C2LastRwHi M ρ r L q) : C2LastRw M ρ r L q := by
  intro n hn σ hCN hGN Lc0 c0 s y s' y' hT hy hy' ht
  by_cases hhi : (split y' (psi (succ s) z z)).1 = (split y (psi (succ s) z z)).1
  · have hrx : r < r + L := par_lt M 2 _ _ hr
    have hrM : r < M.length := by omega
    obtain ⟨hrel, -⟩ := hSh n hn σ hCN hGN Lc0 c0 hT
    have hc0CL : c0 ∈ CL M r := by rw [hT]; simp
    have hc0M : c0 < M.length := (mem_children (cl_mem_children hc0CL)).2
    have hlN : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
    have hnL : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
    have hc0N : c0 < (G2 M r L n).length := by rw [hlN]; omega
    have hotM : isOT (ρ.o c0) = true := I.good.ot_o c0 hc0M
    have hotN : isOT (σ.o c0) = true := hGN.ot_o c0 hc0N
    obtain ⟨hsM, hpM⟩ := cl_vals I.cons I.good hrM
    rw [hT, List.map_append, List.map_singleton] at hsM hpM
    rw [hy] at hsM hpM hrel hotM
    rw [hy'] at hrel hotN
    have hp1 := List.pairwise_append.mp hpM
    have hLs := sumN_dec (Lc0.map ρ.o) (fun t ht => hsM t (List.mem_append_left _ ht)) hp1.1
    have hBc : ∀ q ∈ summands (spArg (ρ.v r) z (sumN (Lc0.map ρ.o))), psi s y z ≤ q := by
      apply spArg_summands_ge ⟨_, _, rfl⟩ (sumN (Lc0.map ρ.o)) z hLs.1
      · rw [hLs.2]; intro q hq; exact hp1.2.2 q hq _ (by simp)
      · simp [summands]
    exact lhdE_step_same_hi hotM hotN hrel hBc ht hhi
  · exact hHi n hn σ hCN hGN Lc0 c0 s y s' y' hT hy hy' ht hhi

#print axioms c2LastRw_of_hi

/-! ## `C2LastRwHi` from a no-crossing condition, by induction along the subtree of `c₀` -/

/-- **A sufficient condition for `C2LastRwHi` (C2, no crossing)**, about the frame of `c₀` at `r` and the frames of
the last counted children inside the subtree of `c₀`.  The columns of the subtree of `c₀` have the frame shape
`FrameShape` (the same children, or the last counted child lowered by `◁`, or no counted child; not a bad-parent
shape).  At each of these frames that rewrites in `M`: if the high parts (at `Ω_{s+1}`) of the arguments of the child
in `M[n]` and in `M` differ, then both arguments have no low part and the frame rewrites in `M[n]` as well. -/
def C2NoCross (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∀ Lc0 c0, CL M r = Lc0 ++ [c0] →
      (∀ i, Anc0 M c0 i → FrameShape M (G2 M r L n) ρ σ i) ∧
      (∀ i, (i = r ∨ Anc0 M c0 i) → ∀ Lc c s y s' y', CL M i = Lc ++ [c] →
        ρ.o c = psi s y z → σ.o c = psi s' y' z →
        (lt (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) y = true ∧ lt (psi (ρ.v i) z z) (psi s y z) = true) →
        (split y' (psi (succ s) z z)).1 ≠ (split y (psi (succ s) z z)).1 →
        (split y (psi (succ s) z z)).2 = z ∧ (split y' (psi (succ s) z z)).2 = z ∧
          (lt (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) y' = true ∧
            lt (psi (ρ.v i) z z) (psi s' y' z) = true))

/-- **The relation of the arguments inside the subtree of `c₀`**, by induction along the last counted children:
for a column `i` of the subtree with `v_N(i) = v_M(i)`, the argument of `o_N(i)` is equal to, or `◁`, the argument
of `o_M(i)`.  At a frame that does not rewrite: `lhdE_step_nn'`; with the same high part: `lhdE_step_same_hi`;
otherwise, by the no-crossing condition, both states are the arguments of the child, one level down. -/
theorem argRel_subtree {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (I : Inv3W M ρ rk)
    {r L : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {c0 : Nat}
    (hFS : ∀ i, Anc0 M c0 i → FrameShape M (G2 M r L n) ρ σ i)
    (hNC : ∀ i, Anc0 M c0 i → ∀ Lc c s y s' y', CL M i = Lc ++ [c] →
        ρ.o c = psi s y z → σ.o c = psi s' y' z →
        (lt (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) y = true ∧ lt (psi (ρ.v i) z z) (psi s y z) = true) →
        (split y' (psi (succ s) z z)).1 ≠ (split y (psi (succ s) z z)).1 →
        (split y (psi (succ s) z z)).2 = z ∧ (split y' (psi (succ s) z z)).2 = z ∧
          (lt (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) y' = true ∧
            lt (psi (ρ.v i) z z) (psi s' y' z) = true)) :
    ∀ m i, M.length - i ≤ m → i < M.length → Anc0 M c0 i → σ.v i = ρ.v i →
      LhdE (spArg (ρ.v i) z (sumN ((CL (G2 M r L n) i).map σ.o)))
        (spArg (ρ.v i) z (sumN ((CL M i).map ρ.o))) := by
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hlN : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
  have hnL : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
  intro m
  induction m with
  | zero => intro i hm hi; omega
  | succ m ih =>
    intro i hm hiM hA hvi
    rcases hFS i hA with ⟨hv, hcl, hsame⟩ | ⟨hv, Lc, c, hclM, hclN, hsame, hl, hot, hchv, hchM⟩ | ⟨hN, hM0⟩
    · rw [hcl, List.map_congr_left hsame]; exact Or.inl rfl
    · have hcCL : c ∈ CL M i := by rw [hclM]; simp
      have hcch := cl_mem_children hcCL
      have hcM : c < M.length := (mem_children hcch).2
      have hpc : par M 0 c = some i := (mem_children_iff.mp hcch).2
      have hic : i < c := par_lt M 0 _ _ hpc
      have hcN : c < (G2 M r L n).length := by rw [hlN]; omega
      obtain ⟨y, hy⟩ := o_form I.cons I.good hcM
      obtain ⟨y', hy'⟩ := o_form hCN hGN hcN
      obtain ⟨hsM, hpM⟩ := cl_vals I.cons I.good hiM
      rw [hclM, List.map_append, List.map_singleton] at hsM hpM
      have hotM : isOT (ρ.o c) = true := I.good.ot_o c hcM
      have hotN : isOT (σ.o c) = true := hot
      have hl' := hl
      rw [hclN, hclM, List.map_append, List.map_singleton, List.map_append, List.map_singleton,
        List.map_congr_left hsame, hy, hy']
      rw [hy] at hsM hpM hotM hl'
      rw [hy'] at hotN hl'
      have hp1 := List.pairwise_append.mp hpM
      have hsN : ∀ t ∈ Lc.map ρ.o ++ [psi (σ.v c) y' z], Single t := by
        intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact hsM t (List.mem_append_left _ ht)
        · simp at ht; rw [ht]; exact ⟨hotN, _, _, rfl⟩
      have hpN : (Lc.map ρ.o ++ [psi (σ.v c) y' z]).Pairwise (fun a b => b ≤ a) := by
        refine List.pairwise_append.mpr ⟨hp1.1, by simp, fun t ht b hb => ?_⟩
        simp at hb; rw [hb]
        exact le_trans (le_of_lt hl'.1) (hp1.2.2 t ht _ (by simp))
      rw [spArg_snoc hsN hpN, spArg_snoc hsM hpM]
      have hLs := sumN_dec (Lc.map ρ.o) (fun t ht => hsM t (List.mem_append_left _ ht)) hp1.1
      have hBc : ∀ q ∈ summands (spArg (ρ.v i) z (sumN (Lc.map ρ.o))), psi (ρ.v c) y z ≤ q := by
        apply spArg_summands_ge ⟨_, _, rfl⟩ (sumN (Lc.map ρ.o)) z hLs.1
        · rw [hLs.2]; intro q hq; exact hp1.2.2 q hq _ (by simp)
        · simp [summands]
      -- a nonzero argument in `M[n]` keeps the subscript
      have hsame_v : y' ≠ z → σ.v c = ρ.v c := by
        intro hy'z
        by_contra hne
        have h := hchv hne
        rw [hy'] at h
        simp only [psi.injEq] at h
        exact hy'z h.2.1
      by_cases ht : lt (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) y = true ∧
          lt (psi (ρ.v i) z z) (psi (ρ.v c) y z) = true
      · by_cases hhi : (split y' (psi (succ (ρ.v c)) z z)).1 = (split y (psi (succ (ρ.v c)) z z)).1
        · exact lhdE_step_same_hi hotM hotN (Or.inr hl') hBc ht hhi
        · obtain ⟨hlo, hlo', ht'⟩ := hNC i hA Lc c _ _ _ _ hclM hy hy' ht hhi
          have hy'z : y' ≠ z := ne_z_of_lt ht'.1
          have hvc := hsame_v hy'z
          rw [hvc] at ht' hotN ⊢
          have hM1 : step (ρ.v i) (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) (ρ.v c) y z = y := by
            unfold step; rw [if_pos ht]; exact H_of_lo_z hotM hlo
          have hN1 : step (ρ.v i) (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) (ρ.v c) y' z = y' := by
            unfold step; rw [if_pos ht']; exact H_of_lo_z hotN hlo'
          rw [hM1, hN1]
          -- one level down
          have hAc : Anc0 M c0 c := Anc0.step hpc hA
          have hih := ih c (by omega) hcM hAc hvc
          have e1 := o_cl_eq I.cons I.good hcM
          have e2 := o_cl_eq hCN hGN hcN
          rw [hy] at e1; rw [hy', hvc] at e2
          simp only [psi.injEq] at e1 e2
          rw [e1.2.1, e2.2.1]
          exact hih
      · have hn' : ¬ (lt (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) y' = true ∧
            lt (psi (ρ.v i) z z) (psi (σ.v c) y' z) = true) := by
          intro ht'
          have hy'z : y' ≠ z := ne_z_of_lt ht'.1
          have hvc := hsame_v hy'z
          rw [hvc] at ht' hl'
          have hyy : y' < y := by
            rcases psi_lt_psi_z_iff.mp hl'.1 with h | ⟨-, h⟩
            · exact absurd h (lt_irrefl' _)
            · exact h
          exact ht ⟨lt_trans (show _ < y' from ht'.1) hyy,
            lt_trans (show psi (ρ.v i) z z < psi (ρ.v c) y' z from ht'.2) hl'.1⟩
        exact lhdE_step_nn' (Or.inr hl') hn' ht hBc
    · rw [hN, hM0]; exact Or.inl rfl

#print axioms argRel_subtree

/-- **`C2LastRwHi` from the no-crossing condition** `C2NoCross` (and `C2LastShape`, which holds by
`c2LastShape_holds`). -/
theorem c2LastRwHi_of_noCross {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (I : Inv3W M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hSh : C2LastShape M ρ r L q) (hNC : C2NoCross M ρ r L q) : C2LastRwHi M ρ r L q := by
  intro n hn σ hCN hGN Lc0 c0 s y s' y' hT hy hy' ht hhi
  obtain ⟨hFS, hNC'⟩ := hNC n hn σ hCN hGN Lc0 c0 hT
  obtain ⟨hlo, hlo', ht'⟩ := hNC' r (Or.inl rfl) Lc0 c0 s y s' y' hT hy hy' ht hhi
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hc0CL : c0 ∈ CL M r := by rw [hT]; simp
  have hc0M : c0 < M.length := (mem_children (cl_mem_children hc0CL)).2
  have hlN : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
  have hnL : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
  have hc0N : c0 < (G2 M r L n).length := by rw [hlN]; omega
  have hotM : isOT (ρ.o c0) = true := I.good.ot_o c0 hc0M
  have hotN : isOT (σ.o c0) = true := hGN.ot_o c0 hc0N
  rw [hy] at hotM; rw [hy'] at hotN
  have hyz : y ≠ z := ne_z_of_lt ht.1
  have hy'z : y' ≠ z := ne_z_of_lt ht'.1
  -- the subscripts: `s = v_M(c₀)`, `s' = v_N(c₀)`, and they agree
  obtain ⟨y0, hy0⟩ := o_form I.cons I.good hc0M
  obtain ⟨y1, hy1⟩ := o_form hCN hGN hc0N
  rw [hy] at hy0; rw [hy'] at hy1
  simp only [psi.injEq] at hy0 hy1
  have hvc : σ.v c0 = ρ.v c0 := by
    by_contra hne
    have h := ((hSh n hn σ hCN hGN Lc0 c0 hT).2 hne).1
    rw [hy] at h
    simp only [psi.injEq] at h
    exact hyz h.2.1
  have hss : s' = s := by rw [hy1.1, hy0.1, hvc]
  subst hss
  have hM1 : step (ρ.v r) (spArg (ρ.v r) z (sumN (Lc0.map ρ.o))) s' y z = y := by
    unfold step; rw [if_pos ht]; exact H_of_lo_z hotM hlo
  have hN1 : step (ρ.v r) (spArg (ρ.v r) z (sumN (Lc0.map ρ.o))) s' y' z = y' := by
    unfold step; rw [if_pos ht']; exact H_of_lo_z hotN hlo'
  rw [hM1, hN1]
  have hih := argRel_subtree I hlen hr hn hCN hGN hFS (fun i hA => hNC' i (Or.inr hA))
    (M.length - c0) c0 (le_refl _) hc0M (Anc0.refl c0) hvc
  have e1 := o_cl_eq I.cons I.good hc0M
  have e2 := o_cl_eq hCN hGN hc0N
  rw [hy] at e1; rw [hy', hvc] at e2
  simp only [psi.injEq] at e1 e2
  rw [e1.2.1, e2.2.1]
  exact hih

#print axioms c2LastRwHi_of_noCross

/-! ## The frame of `q`: `QVSF` from `T2VRASeedC` -/

/-- **Residual (C2, the frame of `q` at `r` in `M[n]`), weak form**: `QPHs` and `QFC`, and `QVSF` only when the frame
does not rewrite with a nonzero high part. -/
def C2QFrameW (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n →
    (∀ m, 1 ≤ m → m < n → ∀ τ, Cons (G2 M r L m) τ → Good3 (G2 M r L m) τ) →
    ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
      G.QPHs (ρ.v r) ((CL M r).map σ.o) (σ.o q) ∧ QFC (ρ.v r) ((CL M r).map σ.o) (σ.o q) ∧
        ((¬ ∃ s y, σ.o q = psi s y z ∧
          (lt (spArg (ρ.v r) z (sumN ((CL M r).map σ.o))) y = true ∧ lt (psi (ρ.v r) z z) (psi s y z) = true) ∧
          (split y (psi (succ s) z z)).1 ≠ z) →
          QVSF (ρ.v r) ((CL M r).map σ.o) (σ.o q))

/-- **`C2QFrame` from its weak form and `T2VRASeedC`**: when the frame of `q` rewrites with a nonzero high part,
`QVSF` is `QVRAt` at the level `v(r)` (`comps V V = []`), a field of the open lemma `T2VRASeedC`. -/
theorem c2QFrame_of_W {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hSC : T2VRASeedC M) (hW : C2QFrameW M ρ r L q) : C2QFrame M ρ r L q := by
  have hM := C.std
  have hS := C.ne
  have I : Inv3W M ρ rk := coreW C.S C.I
  intro n hn hlow σ hCN hGN
  obtain ⟨hP, hF, hV⟩ := hW n hn hlow σ hCN hGN
  refine ⟨hP, ?_, hF⟩
  by_cases h : ∃ s y, σ.o q = psi s y z ∧
      (lt (spArg (ρ.v r) z (sumN ((CL M r).map σ.o))) y = true ∧ lt (psi (ρ.v r) z z) (psi s y z) = true) ∧
      (split y (psi (succ s) z z)).1 ≠ z
  · obtain ⟨s, y, hsy, ht, hhi⟩ := h
    have hrx : r < r + L := par_lt M 2 _ _ hr
    have hrM : r < M.length := by omega
    obtain ⟨hvr, hclN'⟩ := C_root hM hS I hz h2 hlen hr hq hqr hn hCN
    have hclN := hclN' hncl
    have hQ := hSC r L hlen hr ⟨q, hq, hqr, hncl⟩ n hn σ hCN hGN (CL M r) q [] hclN (σ.v r) (Or.inl rfl)
    rw [hvr] at hQ
    have hVot : isOT (ρ.v r) = true := I.good.ot_v r hrM
    intro s2 y2 hsy2 g hg
    rw [hsy] at hsy2
    simp only [psi.injEq] at hsy2
    rw [← hsy2.1] at hg ⊢
    rcases hQ s y hsy ht hhi (fun hlt => lt_irrefl' _ hlt) g hg with h1 | h1 | ⟨d, hd, -⟩
    · exact Or.inl h1
    · exact Or.inr (h1.resolve_right (fun h => h.1 rfl))
    · rw [comps_self_nil hVot] at hd; simp at hd
  · exact hV h

#print axioms c2QFrame_of_W

/-! ## The frame of `q`: `QVSF` and `QFC` from the domination of the components of `s′` -/

/-- **Residual (C2, the frame of `q` at `r` in `M[n]`)**: the kind of the frame (`QPHs`), and the domination of the
components of `s′ = v_N(q) = qnS` at every level `u ≤ v(r)`: each is `≤ Ω_{s′}`, or `≤` the state `X′` before `q`, or
`≤` a component of `v(r)` at `u`. -/
def C2QFrameD (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n →
    (∀ m, 1 ≤ m → m < n → ∀ τ, Cons (G2 M r L m) τ → Good3 (G2 M r L m) τ) →
    ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
      G.QPHs (ρ.v r) ((CL M r).map σ.o) (σ.o q) ∧
        ∀ u, ¬ lt (ρ.v r) u = true → ∀ g ∈ comps u (qnS M ρ r L q),
          g ≤ psi (qnS M ρ r L q) z z ∨ g ≤ spArg (ρ.v r) z (sumN ((CL M r).map σ.o)) ∨
            ∃ d ∈ comps u (ρ.v r), g ≤ d

/-- **`C2QFrame` from `C2QFrameD`**, the root relation `T2C2RootRel4` and the seed fact of `T2BelowAtV3U2`.
`QVSF` is the domination at the level `u = v(r)` (`comps V V = []`).  `FrameDom V X′ s′ (H s′ Y)`: the components of
`s′` by the domination; the components of `X′` because `X′` is equal to, or `◁`, the state `X_M` of `r` in `M`
(`T2C2RootRel4`) and `H(s′, Y) < X_M` (`o_N(r) = ψ_V(H(s′, Y))` is `◁` `o_M(r) = ψ_V(X_M)`, the seed fact). -/
theorem c2QFrame_of_D {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hB : T2BelowAtV3U2 M ρ)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hR4 : T2C2RootRel4 M ρ r L q) (hD : C2QFrameD M ρ r L q) : C2QFrame M ρ r L q := by
  have hM := C.std
  have hS := C.ne
  have I : Inv3W M ρ rk := coreW C.S C.I
  intro n hn hlow σ hCN hGN
  obtain ⟨hP, hDom⟩ := hD n hn hlow σ hCN hGN
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have hpq := par0_q_t2 hM hS I hlen hr hq hqr
  have hlN : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
  have hnL : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
  have hrN : r < (G2 M r L n).length := by rw [hlN]; omega
  have hqN : q < (G2 M r L n).length := by rw [hlN]; omega
  have hVot : isOT (ρ.v r) = true := I.good.ot_v r hrM
  have hvq : σ.v q = qnS M ρ r L q := vq_eq_gexp hM hS I hz h2 hlen hr hn hCN hq hqr
  have hsub : ∀ s y, σ.o q = psi s y z → s = qnS M ρ r L q := by
    intro s y hsy
    obtain ⟨y0, hy0⟩ := o_form hCN hGN hqN
    rw [hsy] at hy0
    simp only [psi.injEq] at hy0
    rw [hy0.1, hvq]
  refine ⟨hP, ?_, ?_⟩
  · -- `QVSF`
    intro s y hsy g hg
    rw [hsub s y hsy] at hg ⊢
    rcases hDom (ρ.v r) (fun h => lt_irrefl' _ h) g hg with h | h | ⟨d, hd, -⟩
    · exact Or.inl h
    · exact Or.inr h
    · rw [comps_self_nil hVot] at hd; simp at hd
  · -- `QFC`
    intro s y hsy ht u hu Cc hBC hOC hWC hCX g hg
    rcases hg with hg | hg
    · -- the components of the state `X′`
      obtain ⟨hvr, hclN'⟩ := C_root hM hS I hz h2 hlen hr hq hqr hn hCN
      have hclN := hclN' hncl
      -- `o_N(r) = ψ_V(H(s, y))`
      obtain ⟨hsN, hpN⟩ := cl_vals hCN hGN hrN
      rw [hclN, List.map_append, List.map_singleton, hsy] at hsN hpN
      have hor := o_cl_eq hCN hGN hrN
      rw [hvr, hclN, List.map_append, List.map_singleton, hsy, spArg_snoc hsN hpN] at hor
      have hstep : step (ρ.v r) (spArg (ρ.v r) z (sumN ((CL M r).map σ.o))) s y z = H s y := by
        unfold step; rw [if_pos ht]
      rw [hstep] at hor
      -- the seed fact: `o_N(r) ◁ o_M(r)`
      have hseed : T2Seed M r L r := Or.inr ⟨q, hq, hqr, hpq⟩
      have hL := ((hB r L hlen hr n hn hlow σ hCN (fun b j _ hjN => by
        cases b
        · exact hGN.ot_v j hjN
        · exact hGN.ot_o j hjN)).2.1 r hseed).1
      rw [hor, o_cl_eq I.cons I.good hrM] at hL
      have hHX : H s y < spArg (ρ.v r) z (sumN ((CL M r).map ρ.o)) := by
        rcases psi_lt_psi_z_iff.mp hL.1 with h | ⟨-, h⟩
        · exact absurd h (lt_irrefl' _)
        · exact h
      rcases hR4 n hn σ hCN hGN with he | hl
      · exfalso
        rw [he] at hBC
        exact lt_irrefl' _ (lt_trans hBC (lt_of_le_of_lt hCX hHX))
      · obtain ⟨d, hd, hgd⟩ := hl.2 u Cc hBC (le_of_lt (lt_of_le_of_lt hCX hHX)) g hg
        rcases List.mem_append.mp hd with hd | hd
        · exact ⟨d, List.mem_cons_of_mem _ (List.mem_append_left _ hd), hgd⟩
        · simp [Gc, comps] at hd
          rw [hd] at hgd
          exact ⟨Cc, List.mem_cons_self .., le_trans hgd (z_le _)⟩
    · -- the components of `s′`
      rw [hsub s y hsy] at hg hOC
      rcases hDom u hu g hg with h | h | ⟨d, hd, hgd⟩
      · exact ⟨Cc, List.mem_cons_self .., le_trans h (le_of_lt hOC)⟩
      · exact ⟨Cc, List.mem_cons_self .., le_trans h (le_of_lt hBC)⟩
      · exact ⟨d, List.mem_cons_of_mem _ (List.mem_append_right _ hd), hgd⟩

#print axioms c2QFrame_of_D

/-! ## The frame of `q` from the states `X′` and `X_M` -/

/-- **Residual (C2, the state before `q` in `M[n]` against the state of `r` in `M`)**.  `X′` is the state after the
counted children `CL M r` with their values in `M[n]`, `X_M` the state with their values in `M` (the argument of
`o_M(r)`), `s′ = qnS = v_N(q)`.
1. `X′` and `X_M`, split at `Ω_{s′+1}`, have one of the kinds `eq`, `pre`, `cut` of `PH3cKindG` at the level `s′`.
2. At every level `u ≤ v(r)`, each component of `s′` is `≤ Ω_{s′}`, or `≤ X′`, or `≤` a component of `v(r)`.
The value of `q` and the copies do not occur. -/
def C2QFrameM (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n →
    (∀ m, 1 ≤ m → m < n → ∀ τ, Cons (G2 M r L m) τ → Good3 (G2 M r L m) τ) →
    ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
      PH3cKindG (spArg (ρ.v r) z (sumN ((CL M r).map σ.o)))
        (split (spArg (ρ.v r) z (sumN ((CL M r).map ρ.o))) (psi (succ (qnS M ρ r L q)) z z)).1
        (split (spArg (ρ.v r) z (sumN ((CL M r).map ρ.o))) (psi (succ (qnS M ρ r L q)) z z)).2
        (qnS M ρ r L q) ∧
        ∀ u, ¬ lt (ρ.v r) u = true → ∀ g ∈ comps u (qnS M ρ r L q),
          g ≤ psi (qnS M ρ r L q) z z ∨ g ≤ spArg (ρ.v r) z (sumN ((CL M r).map σ.o)) ∨
            ∃ d ∈ comps u (ρ.v r), g ≤ d

/-- **`C2QFrameD` from `C2QFrameM`** and the seed fact of `T2BelowAtV3U2`: the kind is kept when the argument of the
child goes down (`ph3cKindG_squeeze`), and the argument `Y` of `o_N(q)` is at most `X_M`: when the frame of `q`
rewrites, `o_N(r) = ψ_V(H(s′, Y))` is `◁` `o_M(r) = ψ_V(X_M)`, and `Y ≤ H(s′, Y)`. -/
theorem c2QFrameD_of_M {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hB : T2BelowAtV3U2 M ρ)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hQM : C2QFrameM M ρ r L q) : C2QFrameD M ρ r L q := by
  have hM := C.std
  have hS := C.ne
  have I : Inv3W M ρ rk := coreW C.S C.I
  intro n hn hlow σ hCN hGN
  obtain ⟨hK, hDom⟩ := hQM n hn hlow σ hCN hGN
  refine ⟨?_, hDom⟩
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have hpq := par0_q_t2 hM hS I hlen hr hq hqr
  have hlN : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
  have hnL : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
  have hrN : r < (G2 M r L n).length := by rw [hlN]; omega
  have hqN : q < (G2 M r L n).length := by rw [hlN]; omega
  have hvq : σ.v q = qnS M ρ r L q := vq_eq_gexp hM hS I hz h2 hlen hr hn hCN hq hqr
  intro s y c hc ht hBz
  -- the form of `o_N(q)`
  obtain ⟨y0, hy0⟩ := o_form hCN hGN hqN
  rw [hc] at hy0
  simp only [psi.injEq] at hy0
  have hs : s = qnS M ρ r L q := by rw [hy0.1, hvq]
  have hcz : c = z := hy0.2.2
  have hsy : σ.o q = psi s y z := by rw [hc, hcz]
  have hcOT : isOT (psi s y z) = true := by rw [← hsy]; exact hGN.ot_o q hqN
  -- `o_N(r) = ψ_V(H(s, y))`
  obtain ⟨hvr, hclN'⟩ := C_root hM hS I hz h2 hlen hr hq hqr hn hCN
  have hclN := hclN' hncl
  obtain ⟨hsN, hpN⟩ := cl_vals hCN hGN hrN
  rw [hclN, List.map_append, List.map_singleton, hsy] at hsN hpN
  have hor := o_cl_eq hCN hGN hrN
  rw [hvr, hclN, List.map_append, List.map_singleton, hsy, spArg_snoc hsN hpN] at hor
  have hstep : step (ρ.v r) (spArg (ρ.v r) z (sumN ((CL M r).map σ.o))) s y z = H s y := by
    unfold step; rw [if_pos ht]
  rw [hstep] at hor
  -- the seed fact: `o_N(r) ◁ o_M(r)`
  have hseed : T2Seed M r L r := Or.inr ⟨q, hq, hqr, hpq⟩
  have hL := ((hB r L hlen hr n hn hlow σ hCN (fun b j _ hjN => by
    cases b
    · exact hGN.ot_v j hjN
    · exact hGN.ot_o j hjN)).2.1 r hseed).1
  rw [hor, o_cl_eq I.cons I.good hrM] at hL
  have hHX : H s y < spArg (ρ.v r) z (sumN ((CL M r).map ρ.o)) := by
    rcases psi_lt_psi_z_iff.mp hL.1 with h | ⟨-, h⟩
    · exact absurd h (lt_irrefl' _)
    · exact h
  have hYX : y ≤ spArg (ρ.v r) z (sumN ((CL M r).map ρ.o)) := le_trans (le_H hcOT) (le_of_lt hHX)
  rw [hs] at ht ⊢
  exact ph3cKindG_squeeze hK ht.1 hYX

#print axioms c2QFrameD_of_M

/-! ## The value of `q` in `M[n]` -/

/-- **The value of `q` in `M[n]`** (`q ≠ r`, any C configuration, `n ≥ 2`), from the value of `r` in `P = M[n − 1]`:
`v_N(q) = s′ = qnS`, and `o_N(q) = ψ_{s′}(step(s′, 0, s′, σ(X_P)))`, where `X_P` is the argument of `o_P(r)` and
`σ = sh (v_P(r)) s′`.  The only counted child of `q` is the first copy `x′` of `r` (`C_qframe`), and
`o_N(x′) = ψ_{s′}(σ(X_P))` by the copy facts (`o_copy_root`).  As in `C_frameV3`, without the C1 condition `un`. -/
theorem C2_qvalue {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r)
    {n : Nat} (hn : 2 ≤ n) {σ ρP : Valn}
    (hCN : Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ)
    (hGN : Good3 (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ)
    (hCP : Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) (n - 1)) ρP)
    (hGP : Good3 (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) (n - 1)) ρP) :
    σ.v q = qnS M ρ r L q ∧
    σ.o q = psi (qnS M ρ r L q) (step (qnS M ρ r L q) z (qnS M ρ r L q) (sh (ρP.v r) (qnS M ρ r L q)
      (spArg (ρP.v r) z (sumN ((CL (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
        (entry M 1 (r + L) - entry M 1 r) (n - 1)) r).map ρP.o)))) z) z := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hvr : σ.v r = ρ.v r := (C_root hM hS I hz h2 hlen hr hq hqr hn hCN).1
  have hvq : σ.v q = qnS M ρ r L q := vq_eq_gexp hM hS I hz h2 hlen hr hn hCN hq hqr
  set d0 := entry M 0 (r + L) - entry M 0 r with hd0def
  set d1 := entry M 1 (r + L) - entry M 1 r with hd1def
  set N := TRIO.gexp M r L d0 d1 n with hN
  set P := TRIO.gexp M r L d0 d1 (n - 1) with hP
  have hL0 : 0 < L := by omega
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  have he0lt := anc0_e0_lt hA (by omega)
  have hd0e : entry M 0 (r + L) = entry M 0 r + d0 := by omega
  have hd0 : 0 < d0 := by omega
  obtain ⟨he2r, h1lt⟩ := par2_facts hX.z2 (by omega) hr
  have hd1 : 0 < d1 := by omega
  have hgx : TRIO.le1 M r (r + L) := by
    obtain ⟨_, _, _, _, hle, _⟩ := (par2_iff M (show r + L < M.length by omega)).mp hr
    exact hle
  have hlN : N.length = r + n * L := TRIO.gexp_length hlen
  have hlP : P.length = r + (n - 1) * L := TRIO.gexp_length hlen
  have hnL2 : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
  have hn1L : L ≤ (n - 1) * L := Nat.le_mul_of_pos_left L (by omega)
  have hxN : r + L < N.length := by omega
  have hrP : r < P.length := by omega
  have hqN : q < N.length := by omega
  have hlen2 : 2 ≤ M.length := by omega
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  have hexp : ∀ m, expand M m = TRIO.gexp M r L d0 d1 m := by
    intro m
    have h := expand_eq_gexp M m hlen2 hzT (by rw [h2, show M.length - 1 = r + L by omega]; exact hr)
    rw [h2, show M.length - 1 = r + L by omega] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  obtain ⟨rkN, hRN⟩ : ∃ rk', Rk N rk' := by
    obtain ⟨rk', h'⟩ := rk_expand_t2 hX hJ hz h2 I.rank n (by omega)
    rw [hexp n] at h'; exact ⟨rk', h'⟩
  obtain ⟨rkP, hRP⟩ : ∃ rk', Rk P rk' := by
    obtain ⟨rk', h'⟩ := rk_expand_t2 hX hJ hz h2 I.rank (n - 1) (by omega)
    rw [hexp (n - 1)] at h'; exact ⟨rk', h'⟩
  obtain ⟨hCLNq, hvx⟩ := C_qframe hM hS I hz h2 hlen hr hq hqr hn hCN hRN hvr
  have hvxq : σ.v (r + L) = qnS M ρ r L q := by rw [hvx, hvq, qnS_vxs]
  -- the copy root `x′`
  have hCR := t2CopyResV3 hM hS I hz h2 r L hlen hr
  have hBEP : BumpE2 P := by rw [hP, ← hexp (n - 1)]; exact (sInvX_expand hX (n - 1)).loc.2.2.1
  obtain ⟨hKV, hB', hV', hVV⟩ := hCR n hn σ ρP hCN hCP hGP
  have hK := t2GuardKids_gexp hlen hL0 hA hd0e hn hd0 hd1 hgx he2r hBEP
  have hRK := t2RootKids_gexp hlen hL0 hA hd0e hn hd0 hd1 hgx he2r hX.r0p hX.loc.1
  have hF := copy_facts_gexp hlen hL0 hA hd0e hn hd0 hd1 hgx he2r hBEP hCN hCP hGP hRP hK hKV hRK hB' hV' hVV
  have hox := o_copy_root hCN hCP hGP hF hrP hxN hV' hVV rfl
  have hoq := o_last_form (Lc := []) hCN hqN (hGN.ot_v q hqN) (by rw [hCLNq]; rfl)
    (fun c hc => single_o hCN hGN (mem_children (cl_mem_children hc)).2) (cl_vals hCN hGN hqN).2 hox
  refine ⟨hvq, ?_⟩
  rw [hoq, hvxq, hvq]; rfl

#print axioms C2_qvalue

/-- **`C2_qvalue` with `v_P(r) = v_M(r)`**: for `n = 2`, `P = M.take x` and `r` is not topped there (`topP_C`,
`v_take_of_untopped`); for `n ≥ 3`, `C_root` at `n − 1`. -/
theorem C2_qvalue_V {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r)
    {n : Nat} (hn : 2 ≤ n) {σ ρP : Valn}
    (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    (hCP : Cons (G2 M r L (n - 1)) ρP) (hGP : Good3 (G2 M r L (n - 1)) ρP) :
    ρP.v r = ρ.v r ∧
    σ.o q = psi (qnS M ρ r L q) (step (qnS M ρ r L q) z (qnS M ρ r L q) (sh (ρ.v r) (qnS M ρ r L q)
      (spArg (ρ.v r) z (sumN ((CL (G2 M r L (n - 1)) r).map ρP.o)))) z) z := by
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hvP : ρP.v r = ρ.v r := by
    rcases Nat.lt_or_ge n 3 with h | h
    · have hn2 : n = 2 := by omega
      subst hn2
      have hP1 : G2 M r L (2 - 1) = M.take (r + L) := gexp_one_gen hlen
      rw [hP1] at hCP
      exact v_take_of_untopped I hlen hrx (topP_C hM hS I hlen hr hq hqr) hCP
    · exact (C_root hM hS I hz h2 hlen hr hq hqr (show 2 ≤ n - 1 by omega) hCP).1
  obtain ⟨-, hoq⟩ := C2_qvalue hM hS I hz h2 hlen hr hq hqr hn hCN hGN hCP hGP
  rw [hvP] at hoq
  exact ⟨hvP, hoq⟩

#print axioms C2_qvalue_V

/-! ## The hypotheses of the top theorems -/

/-- **The hypothesis `hC2R4`** of `translation_order_res30` from `C2Kids6` and the residuals `C2LastShape`,
`C2LastRw`. -/
theorem hC2R4_of (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hSh : T2AtV3 (fun M ρ => C2At C2LastShape M ρ)) (hRw : T2AtV3 (fun M ρ => C2At C2LastRw M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu
  have I : Inv3W M ρ rk := coreW C.S C.I
  exact t2C2RootRel4_of I hlen hr
    (kids_of6 C.std C.ne I hz h2 (hK6 M ρ rk C hz h2) r L q k hlen hr hq hqr hncl hu)
    (hSh M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu) (hRw M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)

/-- **The field `C2r` of `SeedPFResV3R19`** from `C2Kids6` and the residuals `C2LastShape`, `C2QFrame`. -/
theorem hC2r_QPF_of (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hSh : T2AtV3 (fun M ρ => C2At C2LastShape M ρ)) (hQf : T2AtV3 (fun M ρ => C2At C2QFrame M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu
  have I : Inv3W M ρ rk := coreW C.S C.I
  exact seedFr_QPF_C2 C.std C.ne C hlen hr hq hqr
    (kids_of6 C.std C.ne I hz h2 (hK6 M ρ rk C hz h2) r L q k hlen hr hq hqr hncl hu)
    (hSh M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu) (hQf M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)

/-- **The field `C2r` of `SeedVFResV3R21`** from `C2Kids6` and the residuals `C2LastShape`, `C2QFrame`. -/
theorem hC2r_QVF_of (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hSh : T2AtV3 (fun M ρ => C2At C2LastShape M ρ)) (hQf : T2AtV3 (fun M ρ => C2At C2QFrame M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu
  have I : Inv3W M ρ rk := coreW C.S C.I
  exact seedFr_QVF_C2 C.std C.ne C hlen hr hq hqr
    (kids_of6 C.std C.ne I hz h2 (hK6 M ρ rk C hz h2) r L q k hlen hr hq hqr hncl hu)
    (hSh M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu) (hQf M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)

/-- **The hypothesis `hVF21`** of `translation_order_res30` from its two other fields (`qr`: `QRNoSwitchD`; `qnDomF`:
`T2SeedQNDomF`), `C2Kids6` and the residuals `C2LastShape`, `C2QFrame`. -/
theorem hVF21_of (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hSh : T2AtV3 (fun M ρ => C2At C2LastShape M ρ)) (hQf : T2AtV3 (fun M ρ => C2At C2QFrame M ρ))
    (hqr : T2AtV3 (fun M ρ => ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some r → (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] →
      QRNoSwitchD M ρ r L Lc))
    (hqn : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ) :=
  fun M ρ rk C hz h2 =>
    ⟨⟨hqr M ρ rk C hz h2, hC2r_QPF_of hK6 hSh hQf M ρ rk C hz h2⟩, hqn M ρ rk C hz h2,
      hC2r_QVF_of hK6 hSh hQf M ρ rk C hz h2⟩

/-- **`C2LastShape` at every C2 configuration** from the open lemma `T2BelowAtV3U2` and the residual `C2LastV`. -/
theorem hSh_of_v (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hV : T2AtV3 (fun M ρ => C2At C2LastV M ρ)) : T2AtV3 (fun M ρ => C2At C2LastShape M ρ) :=
  fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu =>
    c2LastShape_of_v C hz h2 (hBXU2 M ρ rk C hz h2) hlen hr hq hqr hncl
      (hV M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)

#print axioms hSh_of_v
/-- **`C2LastShape` at every C2 configuration** from the open lemma `T2BelowAtV3U2` alone. -/
theorem hSh_holds (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) :
    T2AtV3 (fun M ρ => C2At C2LastShape M ρ) :=
  fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu =>
    c2LastShape_holds C hz h2 (hBXU2 M ρ rk C hz h2) hlen hr hq hqr hncl

/-- **The second field of `C2Kids6`** (in the stronger form of `T2C2Kids`: without the guards `¬ C2Len1 M q c₀` and
`CL M c₀ ≠ []`) from the open lemma `T2BelowAtV3U2`. -/
theorem kids_field2_holds (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k →
      ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
        ∀ Lc0 c0, CL M r = Lc0 ++ [c0] →
          ∀ s y, σ.o c0 = psi s y z → y ≠ z → ∃ yM, ρ.o c0 = psi s yM z ∧ y ≤ yM) :=
  fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu =>
    kids_field2_of_shape (coreW C.S C.I) hlen hr (hSh_holds hBXU2 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)

/-- **The hypothesis `hC2R4`** from the open lemmas `C2Kids6`, `T2BelowAtV3U2` and the residual `C2LastRw`. -/
theorem hC2R4_of_rw (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hRw : T2AtV3 (fun M ρ => C2At C2LastRw M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q) :=
  hC2R4_of hK6 (hSh_holds hBXU2) hRw

/-- **The field `C2r` of `SeedPFResV3R19`** from `C2Kids6`, `T2BelowAtV3U2` and the residual `C2QFrame`. -/
theorem hC2r_QPF_of_q (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hQf : T2AtV3 (fun M ρ => C2At C2QFrame M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r) :=
  hC2r_QPF_of hK6 (hSh_holds hBXU2) hQf

/-- **The field `C2r` of `SeedVFResV3R21`** from `C2Kids6`, `T2BelowAtV3U2` and the residual `C2QFrame`. -/
theorem hC2r_QVF_of_q (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hQf : T2AtV3 (fun M ρ => C2At C2QFrame M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r) :=
  hC2r_QVF_of hK6 (hSh_holds hBXU2) hQf

/-- **The hypothesis `hVF21`** from its two other fields, `C2Kids6`, `T2BelowAtV3U2` and the residual `C2QFrame`. -/
theorem hVF21_of_q (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hQf : T2AtV3 (fun M ρ => C2At C2QFrame M ρ))
    (hqr : T2AtV3 (fun M ρ => ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some r → (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] →
      QRNoSwitchD M ρ r L Lc))
    (hqn : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ) :=
  hVF21_of hK6 (hSh_holds hBXU2) hQf hqr hqn

/-- **`C2LastRw` at every C2 configuration** from the open lemma `T2BelowAtV3U2` and the residual `C2LastRwHi`. -/
theorem hRw_of_hi (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hHi : T2AtV3 (fun M ρ => C2At C2LastRwHi M ρ)) : T2AtV3 (fun M ρ => C2At C2LastRw M ρ) :=
  fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu =>
    c2LastRw_of_hi (coreW C.S C.I) hlen hr
      (c2LastShape_holds C hz h2 (hBXU2 M ρ rk C hz h2) hlen hr hq hqr hncl)
      (hHi M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)

/-- **The hypothesis `hC2R4`** from the open lemmas `C2Kids6`, `T2BelowAtV3U2` and the residual `C2LastRwHi`. -/
theorem hC2R4_of_rwHi (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hHi : T2AtV3 (fun M ρ => C2At C2LastRwHi M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q) :=
  hC2R4_of_rw hK6 hBXU2 (hRw_of_hi hBXU2 hHi)

/-- **`C2QFrame` at every C2 configuration** from the open lemma `T2VRASeedC` and the weak residual `C2QFrameW`. -/
theorem hQf_of_W (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hW : T2AtV3 (fun M ρ => C2At C2QFrameW M ρ)) : T2AtV3 (fun M ρ => C2At C2QFrame M ρ) :=
  fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu =>
    c2QFrame_of_W C hz h2 hlen hr hq hqr hncl (hSC M ρ rk C hz h2)
      (hW M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)

/-- **The field `C2r` of `SeedPFResV3R19`** from `C2Kids6`, `T2BelowAtV3U2`, `T2VRASeedC` and the residual
`C2QFrameW`. -/
theorem hC2r_QPF_of_qW (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hW : T2AtV3 (fun M ρ => C2At C2QFrameW M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r) :=
  hC2r_QPF_of_q hK6 hBXU2 (hQf_of_W hSC hW)

/-- **The field `C2r` of `SeedVFResV3R21`** from `C2Kids6`, `T2BelowAtV3U2`, `T2VRASeedC` and the residual
`C2QFrameW`. -/
theorem hC2r_QVF_of_qW (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hW : T2AtV3 (fun M ρ => C2At C2QFrameW M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r) :=
  hC2r_QVF_of_q hK6 hBXU2 (hQf_of_W hSC hW)

/-- **The hypothesis `hVF21`** from its two other fields, `C2Kids6`, `T2BelowAtV3U2`, `T2VRASeedC` and the residual
`C2QFrameW`. -/
theorem hVF21_of_qW (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hW : T2AtV3 (fun M ρ => C2At C2QFrameW M ρ))
    (hqr : T2AtV3 (fun M ρ => ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some r → (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] →
      QRNoSwitchD M ρ r L Lc))
    (hqn : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ) :=
  hVF21_of_q hK6 hBXU2 (hQf_of_W hSC hW) hqr hqn

/-- **`C2QFrame` at every C2 configuration** from the open lemma `T2BelowAtV3U2`, the hypothesis `hC2R4` and the
residual `C2QFrameD`. -/
theorem hQf_of_D (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hD : T2AtV3 (fun M ρ => C2At C2QFrameD M ρ)) : T2AtV3 (fun M ρ => C2At C2QFrame M ρ) :=
  fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu =>
    c2QFrame_of_D C hz h2 (hBXU2 M ρ rk C hz h2) hlen hr hq hqr hncl
      (hC2R4 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)
      (hD M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)

/-- **The field `C2r` of `SeedPFResV3R19`** from `C2Kids6`, `T2BelowAtV3U2`, `hC2R4` and the residual `C2QFrameD`. -/
theorem hC2r_QPF_of_qD (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hD : T2AtV3 (fun M ρ => C2At C2QFrameD M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r) :=
  hC2r_QPF_of_q hK6 hBXU2 (hQf_of_D hBXU2 hC2R4 hD)

/-- **The field `C2r` of `SeedVFResV3R21`** from `C2Kids6`, `T2BelowAtV3U2`, `hC2R4` and the residual `C2QFrameD`. -/
theorem hC2r_QVF_of_qD (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hD : T2AtV3 (fun M ρ => C2At C2QFrameD M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r) :=
  hC2r_QVF_of_q hK6 hBXU2 (hQf_of_D hBXU2 hC2R4 hD)

/-- **The hypothesis `hVF21`** from its two other fields, `C2Kids6`, `T2BelowAtV3U2`, `hC2R4` and the residual
`C2QFrameD`. -/
theorem hVF21_of_qD (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hD : T2AtV3 (fun M ρ => C2At C2QFrameD M ρ))
    (hqr : T2AtV3 (fun M ρ => ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some r → (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] →
      QRNoSwitchD M ρ r L Lc))
    (hqn : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ) :=
  hVF21_of_q hK6 hBXU2 (hQf_of_D hBXU2 hC2R4 hD) hqr hqn

/-- **`C2QFrame` at every C2 configuration** from the open lemma `T2BelowAtV3U2`, the hypothesis `hC2R4` and the
residual `C2QFrameM`. -/
theorem hQf_of_M (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hQM : T2AtV3 (fun M ρ => C2At C2QFrameM M ρ)) : T2AtV3 (fun M ρ => C2At C2QFrame M ρ) :=
  hQf_of_D hBXU2 hC2R4 (fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu =>
    c2QFrameD_of_M C hz h2 (hBXU2 M ρ rk C hz h2) hlen hr hq hqr hncl
      (hQM M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu))

/-- **The field `C2r` of `SeedPFResV3R19`** from `C2Kids6`, `T2BelowAtV3U2`, `hC2R4` and the residual `C2QFrameM`. -/
theorem hC2r_QPF_of_qM (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hQM : T2AtV3 (fun M ρ => C2At C2QFrameM M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r) :=
  hC2r_QPF_of_q hK6 hBXU2 (hQf_of_M hBXU2 hC2R4 hQM)

/-- **The field `C2r` of `SeedVFResV3R21`** from `C2Kids6`, `T2BelowAtV3U2`, `hC2R4` and the residual `C2QFrameM`. -/
theorem hC2r_QVF_of_qM (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hQM : T2AtV3 (fun M ρ => C2At C2QFrameM M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r) :=
  hC2r_QVF_of_q hK6 hBXU2 (hQf_of_M hBXU2 hC2R4 hQM)

/-- **The hypothesis `hVF21`** from its two other fields, `C2Kids6`, `T2BelowAtV3U2`, `hC2R4` and the residual
`C2QFrameM`. -/
theorem hVF21_of_qM (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hQM : T2AtV3 (fun M ρ => C2At C2QFrameM M ρ))
    (hqr : T2AtV3 (fun M ρ => ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some r → (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] →
      QRNoSwitchD M ρ r L Lc))
    (hqn : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ) :=
  hVF21_of_q hK6 hBXU2 (hQf_of_M hBXU2 hC2R4 hQM) hqr hqn

#print axioms hQf_of_M
#print axioms hC2r_QPF_of_qM
#print axioms hC2r_QVF_of_qM
#print axioms hVF21_of_qM
#print axioms hQf_of_D
#print axioms hC2r_QPF_of_qD
#print axioms hC2r_QVF_of_qD
#print axioms hVF21_of_qD
#print axioms hQf_of_W
#print axioms hC2r_QPF_of_qW
#print axioms hC2r_QVF_of_qW
#print axioms hVF21_of_qW
/-- **`C2LastRwHi` at every C2 configuration** from the open lemma `T2BelowAtV3U2` and the no-crossing condition
`C2NoCross`. -/
theorem hHi_of_noCross (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hNC : T2AtV3 (fun M ρ => C2At C2NoCross M ρ)) : T2AtV3 (fun M ρ => C2At C2LastRwHi M ρ) :=
  fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu =>
    c2LastRwHi_of_noCross (coreW C.S C.I) hlen hr
      (c2LastShape_holds C hz h2 (hBXU2 M ρ rk C hz h2) hlen hr hq hqr hncl)
      (hNC M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)

#print axioms hHi_of_noCross
#print axioms hRw_of_hi
#print axioms hC2R4_of_rwHi
#print axioms hSh_holds
#print axioms kids_field2_holds
#print axioms hC2R4_of_rw
#print axioms hC2r_QPF_of_q
#print axioms hC2r_QVF_of_q
#print axioms hVF21_of_q
#print axioms hC2R4_of
#print axioms hC2r_QPF_of
#print axioms hC2r_QVF_of
#print axioms hVF21_of

end Ytosk.AC2
