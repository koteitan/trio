/-
**V3AC2Root (2026-11-15): case C2 of `t = 2`, the root `r` in `M[n]`.**

Case C2: `P_0(x) = q ≠ r`, `q` is not the last counted child of `r`, and `x − 1` upgrades.  In `N = M[n]` the counted
children of `r` are those of `M` followed by `q` (`T2C2Kids`, from `C2Kids6`).  Write `CL M r = Lc₀ ++ [c₀]`.

Three statements about `r` are open in the tree:
- `T2C2RootRel4`: the state after `CL M r` in `N` is equal to, or `◁`, the state in `M`;
- `SeedFr QPF M r L r` and `SeedFr QVF M r L r`: the frames of `r` in `N`.

This file reduces them to three narrower residuals:
- `C2LastShape`: the value of `c₀` in `N` is equal to, or `◁`, its value in `M`; when its subscript changes, `c₀` is
  argument-free in `M` and the subscript goes down by `◁`;
- `C2LastRw`: the relation of the states after `c₀`, only when the frame of `c₀` rewrites in `M`;
- `C2QFrame`: `QPHs`, `QVSF` and `QFC` at the one new frame of `r`, the frame of `q`.

Proved here:
- the frames of `r` before `c₀` are those of `M` (the values agree by `T2C2Kids`);
- the frame of `c₀`: `QPHs`, `QF3s`, `QFCo` by the lowering lemmas `qT2P_low`, `qT2F_low`, `qFCo_low`; `QVSF` by
  `vs_changed_bound`;
- `QF3s` at the frame of `q` is vacuous (`CL M r ≠ []`, `t2_qn_struct`);
- `T2C2RootRel4` when the frame of `c₀` does not rewrite in `M` (`lhdE_step_nn'`): then it does not rewrite in `N`
  either (`T2C2Kids`);
- the second field of `T2C2Kids6` follows from `C2LastShape` (`kids_field2_of_shape`).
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

/-- **Residual (C2, the last counted child `c₀` of `r` in `M`)**: its value in `M[n]` is equal to, or `◁`, its value
in `M`; when its subscript changes, `c₀` is argument-free in `M` and the subscript goes down by `◁`. -/
def C2LastShape (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∀ Lc0 c0, CL M r = Lc0 ++ [c0] →
      LhdE (σ.o c0) (ρ.o c0) ∧
      (σ.v c0 ≠ ρ.v c0 → ρ.o c0 = psi (ρ.v c0) z z ∧ Lhd z (σ.v c0) (ρ.v c0))

/-- **Residual (C2, a rewriting frame of `c₀`)**: when the frame of `c₀` at `r` rewrites in `M`, the state after `c₀`
with the value of `M[n]` is equal to, or `◁`, the state in `M`. -/
def C2LastRw (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∀ Lc0 c0 s y s' y', CL M r = Lc0 ++ [c0] → ρ.o c0 = psi s y z → σ.o c0 = psi s' y' z →
      (lt (spArg (ρ.v r) z (sumN (Lc0.map ρ.o))) y = true ∧ lt (psi (ρ.v r) z z) (psi s y z) = true) →
      LhdE (step (ρ.v r) (spArg (ρ.v r) z (sumN (Lc0.map ρ.o))) s' y' z)
        (step (ρ.v r) (spArg (ρ.v r) z (sumN (Lc0.map ρ.o))) s y z)

/-- **Residual (C2, the frame of `q` at `r` in `M[n]`)**: the state before `q` is the state after `CL M r`. -/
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

#print axioms hC2R4_of
#print axioms hC2r_QPF_of
#print axioms hC2r_QVF_of
#print axioms hVF21_of

end Ytosk.AC2
