import Ytosk.V3RPReachProof

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

/-- The diagonal node's index is always at most the index of its big cofinality. -/
theorem diag_node_index {a B ν t : T} (h : DiagAt a B ν t) : ¬ ν < a := by
  induction h with
  | here _ _ h => exact h
  | rest _ ih => exact ih
  | arg _ _ _ ih => exact ih
  | sub _ _ _ ih => exact ih

/-- A collapse frame preserves the diagonal argument and cofinality, possibly changing its node index. -/
theorem diag_step_frame {a B ν v pre s y : T} (hot : isOT (psi s y z) = true)
    (hD : DiagAt a B ν (psi s y z)) : ∃ a', DiagAt a' B ν (psi v (step v pre s y z) z) := by
  obtain ⟨hB, hcB⟩ := hD.node
  obtain ⟨a', _, h⟩ := diag_oframe hot ⟨a, diag_node_index hD, hD⟩ rfl hB hcB
  exact ⟨a', h⟩

/-- The counted-child case of HDiagStep, without any diagonal-case or ancestor hypotheses. -/
theorem diag_o_last_counted {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {c d : Nat} {L : List Nat} (hc : c < M.length) (hCL : CL M c = L ++ [d])
    {a B ν : T} (hD : DiagAt a B ν (ρ.o d)) : ∃ a', DiagAt a' B ν (ρ.o c) := by
  have hdCL : d ∈ CL M c := by rw [hCL]; simp
  have hdM := (mem_children (cl_mem_children hdCL)).2
  obtain ⟨hs, hp⟩ := cl_vals hC hG hc
  have hs' : ∀ t ∈ L.map ρ.o ++ [ρ.o d], Single t := by simpa [hCL] using hs
  have hp' : (L.map ρ.o ++ [ρ.o d]).Pairwise (fun a b => b ≤ a) := by simpa [hCL] using hp
  obtain ⟨s, y, hsy⟩ := o_psi_form hC hdM
  rw [hsy] at hD
  rw [o_cl_eq hC hG hc, hCL, List.map_append, List.map_singleton,
    sumN_snoc_dec hs' hp', spArg_app, hsy, spArg_single]
  exact diag_step_frame (by rw [← hsy]; exact hG.ot_o d hdM) hD

/-- Entering the index when there are no counted children preserves every diagonal point. -/
theorem diag_o_of_v {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {i : Nat} (hi : i < M.length) (hCL : CL M i = [])
    {a B ν : T} (hD : DiagAt a B ν (ρ.v i)) : DiagAt a B ν (ρ.o i) := by
  rw [o_cl_eq hC hG hi, hCL]
  change DiagAt a B ν (psi (ρ.v i) z z)
  exact DiagAt.sub hD.ne_z hD.not_succ hD

/-- The reverse direction identifies the diagonal point when entering an empty o-frame. -/
theorem diag_v_of_o {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {i : Nat} (hi : i < M.length) (hCL : CL M i = [])
    {a B ν : T} (hD : DiagAt a B ν (ρ.o i)) : DiagAt a B ν (ρ.v i) := by
  rw [o_cl_eq hC hG hi, hCL] at hD
  change DiagAt a B ν (psi (ρ.v i) z z) at hD
  cases hD with
  | here hb _ _ => exact False.elim (hb rfl)
  | arg hb _ _ => exact False.elim (hb rfl)
  | sub _ _ h => exact h

private theorem diag_add_right {A t a B ν : T} (hD : DiagAt a B ν t) :
    DiagAt a B ν (add A t) := by
  obtain ⟨P, he, _⟩ := add_eq_app_prefix A t
  rw [he]
  exact WfCofC2.diagAt_app hD P

private theorem diag_sumN_snoc {L : List T} {t a B ν : T}
    (hL : ∀ t ∈ L, isOT t = true) (ht : isOT t = true) (hD : DiagAt a B ν t) :
    DiagAt a B ν (sumN (L ++ [t])) := by
  rw [sumN_snoc_add hL ht]
  exact diag_add_right hD

private theorem diag_bump_ot {M : Mat} {ρ : Valn} (hG : Good3 M ρ) (i j : Nat) :
    isOT (bumpTerm M ρ i j) = true := by
  unfold bumpTerm
  split
  · apply isOT_omega
    exact isOT_sumN _ (fun t ht => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
      exact hG.ot_o k (mem_children hk).2)
  · rfl

/-- Reverse transmission along a bump step: the node index itself is unchanged. -/
theorem diag_v_last_bump_child {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {i j k : Nat} {J R K : List Nat} (hi : i < M.length)
    (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i ≠ 0)
    (hch : children M i = J ++ j :: R) (hjb : col M j = bump M i)
    (hR : ∀ e ∈ R, col M e ≠ bump M i) (hk : children M j = K ++ [k])
    {a B ν : T} (hD : DiagAt a B ν (ρ.o k)) : DiagAt a B ν (ρ.v i) := by
  have hkM : k < M.length := (mem_children (show k ∈ children M j by rw [hk]; simp)).2
  have hK : ∀ t ∈ K.map ρ.o, isOT t = true := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact hG.ot_o e (mem_children (show e ∈ children M j by rw [hk]; simp [he])).2
  have hGOT : isOT (sumN ((children M j).map ρ.o)) = true :=
    isOT_sumN _ (fun t ht => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      exact hG.ot_o e (mem_children he).2)
  have hGD : DiagAt a B ν (sumN ((children M j).map ρ.o)) := by
    rw [hk, List.map_append, List.map_singleton]
    exact diag_sumN_snoc hK (hG.ot_o k hkM) hD
  have hbD : DiagAt a B ν (bumpTerm M ρ i j) := by
    simp only [bumpTerm, if_pos hjb]
    exact diag_omega hGOT hGD
  have hJ : ∀ t ∈ one :: J.map (bumpTerm M ρ i) ++ [bumpTerm M ρ i j], isOT t = true := by
    intro t ht
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (rfl | ht) | rfl
    · exact isOT_one
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht; exact diag_bump_ot hG i e
    · exact diag_bump_ot hG i j
  have hz : ∀ t ∈ R.map (bumpTerm M ρ i), t = z := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    simp [bumpTerm, hR e he]
  have hED : DiagAt a B ν (sumN (one :: (children M i).map (bumpTerm M ρ i))) := by
    rw [hch]
    have he : one :: (J ++ j :: R).map (bumpTerm M ρ i) =
        (one :: J.map (bumpTerm M ρ i) ++ [bumpTerm M ρ i j]) ++ R.map (bumpTerm M ρ i) := by simp
    rw [he, sumN_append_zeros hJ _ hz]
    exact diag_sumN_snoc (fun t ht => hJ t (List.mem_append_left _ ht)) (diag_bump_ot hG i j) hbD
  have hEOT : isOT (sumN (one :: (children M i).map (bumpTerm M ρ i))) = true := by
    apply isOT_sumN
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact isOT_one
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht; exact diag_bump_ot hG i e
  rw [(hC i hi).2]
  simp only [vRhs, if_neg h1, if_neg h2]
  rw [sf_ot (isOT_add (vOpt_ot hG hi) (isOT_omega hEOT))]
  exact diag_add_right (diag_omega hEOT hED)

/-- A diagonal point at a later call propagates backwards through every column step. -/
theorem colStep_diag {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {c d : ColCall} (h : ColStep M c d) {a B ν : T}
    (hD : DiagAt a B ν (valB ρ d.1 d.2)) : ∃ a', DiagAt a' B ν (valB ρ c.1 c.2) := by
  cases h with
  | counted hi hCL => exact diag_o_last_counted hC hG hi hCL hD
  | uncounted hi hCL => exact ⟨a, diag_o_of_v hC hG hi hCL hD⟩
  | upgrade hi h1 h2 hu =>
    have hv := v_upg_eq hC hi h1 h2 hu (vOpt_ot hG hi)
      (fun _ _ _ k hk => hG.ot_o k (mem_children hk).2)
    exact ⟨a, by simpa only [valB, hv] using hD⟩
  | bump hi h1 h2 hch hjb hR hk =>
    exact ⟨a, diag_v_last_bump_child hC hG hi h1 h2 hch hjb hR hk hD⟩

theorem colPath_diag {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {c d : ColCall} (h : ColPath M c d) {a B ν : T}
    (hD : DiagAt a B ν (valB ρ d.1 d.2)) : ∃ a', DiagAt a' B ν (valB ρ c.1 c.2) := by
  induction h generalizing a with
  | refl => exact ⟨a, hD⟩
  | tail _ hs ih =>
    obtain ⟨a', h'⟩ := colStep_diag hC hG hs hD
    exact ih h'

/-- On the final ancestor path, a counted child is automatically the last counted child. -/
theorem diag_step_counted {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {c d x : Nat} (hx : x + 1 = M.length) (hpar : par M 0 d = some c)
    (hdx : Anc0 M d x) (hcnt : Counted M c d)
    {a B ν : T} (hD : DiagAt a B ν (ρ.o d)) : ∃ a', DiagAt a' B ν (ρ.o c) := by
  have hdM : d < M.length := by have := hdx.le; omega
  have hcM : c < M.length := by have := par_lt M 0 d c hpar; omega
  have hdch : d ∈ children M c := mem_children_iff.mpr ⟨hdM, hpar⟩
  have hdCL : d ∈ CL M c := List.mem_filter.mpr ⟨hdch, by simpa using hcnt⟩
  have hmax : ∀ e ∈ CL M c, e ≤ d := by
    intro e he
    exact children_le_of_anc_last hdx hx hpar e (cl_mem_children he)
  have hCL := split_last_max _ d (cl_sorted M c) hdCL hmax
  exact diag_o_last_counted hC hG hcM hCL hD

/-- The counted branch in the exact HDiagStep context, reusing the existing good-valuation leaf. -/
theorem hDiagStep_counted (hGood : WfCofH2.HGood3)
    {A : Mat} {tA a b μ : T} (hcase : Ytosk.DiagCase A tA a b μ)
    {r : Nat} (hr : Ytosk.BRoot A r) {ρ : Valn} {rk : Bool → Nat → Nat}
    (hC : Cons A ρ) (hR : Rk A rk) {c d : Nat} (hpar : par A 0 d = some c)
    (hdr : Anc0 A d r) (hcnt : Counted A c d)
    {a' B ν : T} (hD : DiagAt a' B ν (ρ.o d)) : ∃ a'', DiagAt a'' B ν (ρ.o c) := by
  obtain ⟨hA, hS, hne, _, _, _⟩ := hcase
  have hG := hGood A ρ rk hA hS hne hC hR
  have hlen : 0 < A.length := List.length_pos_of_ne_nil hne
  have hrx : Anc0 A r (A.length - 1) := anc0_of_par A _ r _ hr
  exact diag_step_counted hC hG (by omega) hpar (hdr.trans hrx) hcnt hD

#print axioms diag_node_index
#print axioms diag_step_frame
#print axioms diag_o_last_counted
#print axioms diag_o_of_v
#print axioms diag_v_of_o
#print axioms diag_v_last_bump_child
#print axioms colStep_diag
#print axioms colPath_diag
#print axioms diag_step_counted
#print axioms hDiagStep_counted

end Ytosk.V3Main.SeedPF
