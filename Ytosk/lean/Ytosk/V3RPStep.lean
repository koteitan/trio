import Ytosk.V3RPType

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

/-- The result of entering a nonzero argument on the rightmost path. -/
def rpArg (t : T) : Bool := if isSucc t then true else rpSucc t

theorem rpSucc_app (A : T) {B : T} (hB : B ≠ z) : rpSucc (app A B) = rpSucc B := by
  induction A with
  | z => rfl
  | psi a b c _ _ ih =>
    have hn : app c B ≠ z := fun h => hB (app_eq_z h).2
    simpa [app, rpSucc, hn] using ih

theorem rpSucc_last (t : T) : rpSucc (last t) = rpSucc t := by
  induction t with
  | z => rfl
  | psi a b c _ _ ih => cases c <;> simpa [last, rpSucc] using ih

theorem rpSucc_add (A : T) {B : T} (hB : B ≠ z) : rpSucc (add A B) = rpSucc B := by
  induction A with
  | z => rfl
  | psi a b c _ _ ih =>
    cases B with
    | z => contradiction
    | psi d e f =>
      rw [add_psi_psi]
      split
      · rfl
      · have hn : add c (psi d e f) ≠ z := by
          intro hz
          have := add_eq_z' hz
          simp at this
        simpa [rpSucc, hn] using ih

theorem rpArg_app (A : T) {B : T} (hB : B ≠ z) : rpArg (app A B) = rpArg B := by
  simp [rpArg, isSucc_app A hB, rpSucc_app A hB]

theorem rpSucc_psi_arg (a : T) {b : T} (hb : b ≠ z) : rpSucc (psi a b z) = rpArg b := by
  simp [rpSucc, rpArg, hb]

theorem rp_o_no_counted {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {i : Nat} (hi : i < M.length) (hCL : CL M i = []) :
    rpSucc (ρ.o i) = (if ρ.v i ≠ z ∧ isSucc (ρ.v i) = false then rpSucc (ρ.v i) else false) := by
  rw [o_cl_eq hC hG hi, hCL]
  simp [sumN, spArg, rpSucc]

theorem rp_v_no_upgrade {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {i : Nat} (hi : i < M.length) (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i = 0)
    (hu : upg M i = none) : isSucc (ρ.v i) = true := by
  rw [(hC i hi).2]
  simp only [vRhs, if_neg h1, if_pos h2, hu]
  rw [sf_ot (isOT_add (vOpt_ot hG hi) isOT_one)]
  simp [isSucc, one, last_add_single]

theorem rp_v_upgrade {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {i k : Nat} (hi : i < M.length) (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i = 0)
    (hu : upg M i = some k) :
    rpSucc (ρ.v i) = rpSucc (ρ.v k) ∧ isSucc (ρ.v i) = isSucc (ρ.v k) := by
  have hv := v_upg_eq hC hi h1 h2 hu (vOpt_ot hG hi)
    (fun j hj _ k' hk' => hG.ot_o k' (mem_children hk').2)
  rw [hv]
  exact ⟨rfl, rfl⟩

theorem rpArg_single (s y : T) : rpArg (psi s y z) = (if psi s y z = one then true else rpSucc (psi s y z)) := by
  simp [rpArg, isSucc, last]

theorem rpArg_add_single (A s y : T) : rpArg (add A (psi s y z)) = rpArg (psi s y z) := by
  simp only [rpArg, isSucc, last_add_single]
  rw [rpSucc_add A (by simp)]
  rfl

theorem rpArg_H {s y : T} (hot : isOT (psi s y z) = true) (hy : y ≠ z) :
    rpArg (H s y) = rpArg (psi s y z) := by
  rw [H_eq hot]
  split
  · rename_i hlo
    have he := split_app (psi (succ s) z z) y
    rw [hlo] at he
    rw [he]
    simp [rpArg, isSucc, last, one, hy, rpSucc_psi_arg s hy]
  · rw [rpArg_app _ (by simp)]

theorem rpArg_step {a B s y : T} (hot : isOT (psi s y z) = true) :
    rpArg (step a B s y z) = rpArg (psi s y z) := by
  unfold step
  split
  · rename_i ht
    apply rpArg_H hot
    intro hy
    subst y
    exact T.not_lt_z _ ht.1
  · exact rpArg_add_single _ _ _

theorem rp_o_counted {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {i e : Nat} {Lc : List Nat} (hi : i < M.length) (hCL : CL M i = Lc ++ [e]) :
    rpSucc (ρ.o i) = (if ρ.o e = one then true else rpSucc (ρ.o e)) := by
  have he : e ∈ CL M i := by rw [hCL]; simp
  have heM := (mem_children (List.mem_filter.mp he).1).2
  obtain ⟨hs, hp⟩ := cl_vals hC hG hi
  have hs' : ∀ t ∈ Lc.map ρ.o ++ [ρ.o e], Single t := by simpa [hCL] using hs
  have hp' : (Lc.map ρ.o ++ [ρ.o e]).Pairwise (fun a b => b ≤ a) := by simpa [hCL] using hp
  have hne : CL M i ≠ [] := by rw [hCL]; simp
  rw [o_cl_eq hC hG hi, rpSucc_psi_arg _ (ne_of_gt (arg_lt_of_cl hC hG hi hne))]
  rw [hCL, List.map_append, List.map_singleton, sumN_snoc_dec hs' hp', spArg_app]
  obtain ⟨s, y, hsy⟩ := o_psi_form hC heM
  rw [hsy, spArg_single, rpArg_step (by rw [← hsy]; exact hG.ot_o e heM), rpArg_single]

theorem rpArg_psi_rest (s y : T) {c : T} (hc : c ≠ z) : rpArg (psi s y c) = rpArg c := by
  have he : psi s y c = app (psi s y z) c := rfl
  rw [he, rpArg_app _ hc]

theorem rpSucc_omega {x : T} (hx : isOT x = true) (hne : x ≠ z) :
    rpSucc (omega x) = rpArg x := by
  by_cases hsmall : x < E0
  · rw [omega_small hsmall, rpSucc_psi_arg _ hne]
  · cases x with
    | z => contradiction
    | psi s b c =>
      rw [omega_big hx hsmall]
      by_cases hlo : (split b (psi (succ s) z z)).2 = z
      · rw [if_pos hlo]
        by_cases hc : c = z
        · subst c
          have he := split_app (psi (succ s) z z) b
          rw [hlo] at he
          simp only [app_z_right] at he ⊢
          rw [he]
          by_cases hb : b = z
          · subst b
            have hs : s ≠ z := by
              intro hs
              subst s
              exact hsmall (by decide)
            simp [rpArg, isSucc, last, one, hs]
          · simp [rpArg, isSucc, last, one, hb]
        · rw [rpSucc_psi_arg _ (by intro he; exact hc (app_eq_z he).2),
            rpArg_app _ hc, rpArg_psi_rest _ _ hc]
      · rw [if_neg hlo, rpSucc_psi_arg _ (by intro he; exact (by simp : psi s b c ≠ z) (app_eq_z he).2), rpArg_app _ (by simp)]

theorem rpArg_omega {x : T} (hx : isOT x = true) :
    rpArg (omega x) = (if x = z then true else rpArg x) := by
  by_cases hz : x = z
  · subst x; decide
  · rw [if_neg hz]
    have hlt := omega_lt_omega isOT_z hx (lt_of_le_of_ne (z_le x) (Ne.symm hz))
    have hno : omega x ≠ one := by
      intro he
      rw [show omega z = one by decide, he] at hlt
      exact lt_irrefl' _ hlt
    obtain ⟨_, s, y, he⟩ := single_omega hx
    rw [he, rpArg_single, if_neg (by simpa [← he] using hno), ← he, rpSucc_omega hx hz]

theorem rpArg_sumN_snoc {l : List T} {t : T} (hl : ∀ u ∈ l, isOT u = true)
    (ht : isOT t = true) (htz : t ≠ z) : rpArg (sumN (l ++ [t])) = rpArg t := by
  rw [sumN_snoc_add hl ht]
  unfold rpArg
  have hlast : last (add (sumN l) t) = last t := by
    induction (sumN l) with
    | z => rfl
    | psi a b c _ _ ih =>
      cases t with
      | z => contradiction
      | psi d e f =>
        rw [add_psi_psi]
        split
        · rfl
        · have hn := add_ne_z_right c (by simp : psi d e f ≠ z)
          cases he : add c (psi d e f) with
          | z => exact absurd he hn
          | psi a' b' c' => simpa only [last, ← he] using ih
  rw [show isSucc (add (sumN l) t) = isSucc t from congrArg (fun x => x == one) hlast,
    rpSucc_add _ htz]

private theorem rp_bump_ot {M : Mat} {ρ : Valn} (hG : Good3 M ρ) (i j : Nat) :
    isOT (bumpTerm M ρ i j) = true := by
  unfold bumpTerm
  split
  · apply isOT_omega
    exact isOT_sumN _ (fun t ht => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
      exact hG.ot_o k (mem_children hk).2)
  · rfl

/-- The bump branch follows the final nonzero input of its exponent. -/
theorem rp_v_bump_exponent {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {i : Nat} (hi : i < M.length) (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i ≠ 0) :
    rpSucc (ρ.v i) = rpArg (sumN (one :: (children M i).map (bumpTerm M ρ i))) := by
  have hl : ∀ t ∈ (children M i).map (bumpTerm M ρ i), isOT t = true := by
    intro t ht
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    exact rp_bump_ot hG i j
  have hE : isOT (sumN (one :: (children M i).map (bumpTerm M ρ i))) = true :=
    isOT_sumN _ (by simp only [List.mem_cons]; intro t ht; rcases ht with rfl | ht; exact isOT_one; exact hl t ht)
  rw [(hC i hi).2]
  simp only [vRhs, if_neg h1, if_neg h2]
  rw [sf_ot (isOT_add (vOpt_ot hG hi) (isOT_omega hE)),
    rpSucc_add _ (omega_ne_z _), rpSucc_omega hE (sumN_one_cons_ne_z hl)]

theorem rp_v_no_bump {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {i : Nat} (hi : i < M.length) (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i ≠ 0)
    (hn : ∀ j ∈ children M i, col M j ≠ bump M i) : rpSucc (ρ.v i) = true := by
  rw [rp_v_bump_exponent hC hG hi h1 h2]
  have hz : ∀ t ∈ (children M i).map (bumpTerm M ρ i), t = z := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    simp [bumpTerm, hn j hj]
  rw [sumN_one_zeros hz]
  decide

/-- A final bump child is specified by a list split, with no later bump child. -/
theorem rp_v_last_bump {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {i j : Nat} {J R : List Nat} (hi : i < M.length)
    (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i ≠ 0)
    (hch : children M i = J ++ j :: R) (hjb : col M j = bump M i)
    (hR : ∀ e ∈ R, col M e ≠ bump M i) :
    rpSucc (ρ.v i) = if children M j = [] then true else rpArg (sumN ((children M j).map ρ.o)) := by
  rw [rp_v_bump_exponent hC hG hi h1 h2, hch]
  have hJ : ∀ t ∈ one :: J.map (bumpTerm M ρ i) ++ [bumpTerm M ρ i j], isOT t = true := by
    intro t ht
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (rfl | ht) | rfl
    · exact isOT_one
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht; exact rp_bump_ot hG i k
    · exact rp_bump_ot hG i j
  have hz : ∀ t ∈ R.map (bumpTerm M ρ i), t = z := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    simp [bumpTerm, hR e he]
  have he : one :: (J ++ j :: R).map (bumpTerm M ρ i) =
      (one :: J.map (bumpTerm M ρ i) ++ [bumpTerm M ρ i j]) ++ R.map (bumpTerm M ρ i) := by simp
  rw [he, sumN_append_zeros hJ _ hz,
    rpArg_sumN_snoc (fun t ht => hJ t (List.mem_append_left _ ht)) (rp_bump_ot hG i j)]
  · have hO : isOT (sumN ((children M j).map ρ.o)) = true :=
      isOT_sumN _ (fun t ht => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht; exact hG.ot_o k (mem_children hk).2)
    simp only [bumpTerm, if_pos hjb]
    rw [rpArg_omega hO]
    have hziff : sumN ((children M j).map ρ.o) = z ↔ children M j = [] := by
      constructor
      · intro hs
        by_contra hn
        have hs' : ∀ t ∈ (children M j).map ρ.o, Single t := by
          intro t ht
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
          exact single_o hC hG (mem_children hk).2
        apply (sumN_ne_z_of (by simpa using hn) ?_) hs
        intro t ht
        obtain ⟨hot, s, y, rfl⟩ := hs' t ht
        exact ⟨by simp, hot⟩
      · intro he; simp [he, sumN]
    simp only [hziff]
  · simp only [bumpTerm, if_pos hjb]
    exact omega_ne_z _

/-- A leaf at the last bump child ends the value path. -/
theorem rp_v_last_bump_leaf {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {i j : Nat} {J R : List Nat} (hi : i < M.length)
    (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i ≠ 0)
    (hch : children M i = J ++ j :: R) (hjb : col M j = bump M i)
    (hR : ∀ e ∈ R, col M e ≠ bump M i) (hj : children M j = []) :
    rpSucc (ρ.v i) = true := by
  rw [rp_v_last_bump hC hG hi h1 h2 hch hjb hR, if_pos hj]

/-- A nonleaf at the last bump child follows its final child's o-value. -/
theorem rp_v_last_bump_child {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {i j k : Nat} {J R K : List Nat} (hi : i < M.length)
    (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i ≠ 0)
    (hch : children M i = J ++ j :: R) (hjb : col M j = bump M i)
    (hR : ∀ e ∈ R, col M e ≠ bump M i) (hk : children M j = K ++ [k]) :
    rpSucc (ρ.v i) = (if ρ.o k = one then true else rpSucc (ρ.o k)) := by
  have hkM : k < M.length := (mem_children (by rw [hk]; simp)).2
  rw [rp_v_last_bump hC hG hi h1 h2 hch hjb hR, if_neg (by rw [hk]; simp), hk,
    List.map_append, List.map_singleton]
  have hK : ∀ t ∈ K.map ρ.o, isOT t = true := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact hG.ot_o e (mem_children (by rw [hk]; simp [he])).2
  obtain ⟨s, y, hsy⟩ := o_psi_form hC hkM
  rw [rpArg_sumN_snoc hK (hG.ot_o k hkM) (by rw [hsy]; simp), hsy, rpArg_single]

/-- A zero row-1 value stops immediately. -/
theorem rp_v_row1_zero {M : Mat} {ρ : Valn} (hC : Cons M ρ) {i : Nat}
    (hi : i < M.length) (h1 : entry M 1 i = 0) : ρ.v i = z ∧ rpSucc (ρ.v i) = false := by
  have hv : ρ.v i = z := by rw [(hC i hi).2]; simp [vRhs, h1]
  exact ⟨hv, by rw [hv]; rfl⟩

private theorem rp_last_cl_nil {M : Mat} {x : Nat} (hx : x + 1 = M.length) : CL M x = [] := by
  simp [CL, children_last hx]

theorem rp_last_type1 {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {x : Nat} (hx : x + 1 = M.length) (h1 : entry M 1 x ≠ 0) (h2 : entry M 2 x = 0) :
    upg M x = none ∧ isSucc (ρ.v x) = true ∧ rpSucc (ρ.o x) = false := by
  have hu := upg_last_none hx
  have hs := rp_v_no_upgrade hC hG (by omega) h1 h2 hu
  refine ⟨hu, hs, ?_⟩
  rw [rp_o_no_counted hC hG (by omega) (rp_last_cl_nil hx)]
  simp [hs]

theorem rp_last_type2 {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {x : Nat} (hx : x + 1 = M.length) (h1 : entry M 1 x ≠ 0) (h2 : entry M 2 x ≠ 0) :
    rpSucc (ρ.v x) = true := by
  apply rp_v_no_bump hC hG (by omega) h1 h2
  simp [children_last hx]

theorem rp_last_type0 {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {x : Nat} (hx : x + 1 = M.length) (h1 : entry M 1 x = 0) : ρ.o x = one := by
  rw [o_cl_eq hC hG (by omega), rp_last_cl_nil hx, (rp_v_row1_zero hC (by omega) h1).1]
  rfl

#print axioms rpSucc_app
#print axioms rpSucc_last
#print axioms rpSucc_add
#print axioms rpArg_app
#print axioms rpSucc_psi_arg
#print axioms rp_o_no_counted
#print axioms rp_v_no_upgrade
#print axioms rp_v_upgrade
#print axioms rpArg_single
#print axioms rpArg_add_single
#print axioms rpArg_H
#print axioms rpArg_step
#print axioms rp_o_counted
#print axioms rpArg_psi_rest
#print axioms rpSucc_omega
#print axioms rpArg_omega
#print axioms rpArg_sumN_snoc
#print axioms rp_bump_ot
#print axioms rp_v_bump_exponent
#print axioms rp_v_no_bump
#print axioms rp_v_last_bump
#print axioms rp_v_last_bump_leaf
#print axioms rp_v_last_bump_child
#print axioms rp_v_row1_zero
#print axioms rp_last_cl_nil
#print axioms rp_last_type1
#print axioms rp_last_type2
#print axioms rp_last_type0

end Ytosk.V3Main.SeedPF
