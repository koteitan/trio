import Inverse.VaultReturnBranchExit

/-! # The last counted children in matched prefixes occupy the same offset -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {A D : List Nat}

theorem last_before (hs : standard M) (hv : Prior M) (he : CL (M.take u) i = D ++ [d])
    (ch : c ∈ children M i) (lt : c < u) :
    (CL (M.take c) i).length < (CL (M.take u) i).length ↔ c ≤ d := by
  obtain ⟨L,e,le⟩ := cl_tail (Sibling.take hs) (prior_part hv u)
    (by rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true lt⟩ : c ∈ children _ i)
  rw [List.take_take,min_eq_left lt.le] at e
  constructor
  · intro len
    rcases nil_or_snoc L with rfl|⟨B,b,rfl⟩
    · rw [e,List.append_nil] at len;omega
    have eq : d = b := by
      have h := he.symm.trans e
      rw [← List.append_assoc] at h
      simpa using congrArg List.getLast? h
    exact eq.symm ▸ le b (by simp)
  intro cd
  have ne : L ≠ [] := by
    intro h
    rw [h,List.append_nil] at e
    have mem : d ∈ CL (M.take c) i := by rw [← e,he];simp
    have := (mem_children (cl_mem_children mem)).2
    rw [List.length_take] at this
    omega
  rw [e,List.length_append]
  have := List.length_pos_of_ne_nil ne
  omega

theorem HeartMatch.child_iff (hs : standard M) (f : HeartMatch M x i r u)
    (xl : x+u ≤ M.length) (il : i+u ≤ M.length) (lt : m < u) :
    x+m ∈ children M x ↔ i+m ∈ children M i := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have dep := f.depth lt
  have base := f.depth (by omega : 0 < u)
  simp only [Nat.add_zero] at base
  have anc : Anc0 M x (x+m) ↔ Anc0 M i (i+m) :=
    f.ancestor lt.le (Nat.zero_le _) dep
  constructor
  · intro ch
    have := (mem_children ch).1
    obtain ⟨k,hk,h⟩ := child_toward (anc.mp (anc0_of_child ch)) (by omega) (by omega)
    have := X.r0p _ _ (mem_children_iff.mp ch).2
    have := X.r0p _ _ (mem_children_iff.mp hk).2
    obtain rfl : k = i+m := by by_contra ne;have := anc0_e0_lt h ne;omega
    exact hk
  intro ch
  have := (mem_children ch).1
  obtain ⟨k,hk,h⟩ := child_toward (anc.mpr (anc0_of_child ch)) (by omega) (by omega)
  have := X.r0p _ _ (mem_children_iff.mp ch).2
  have := X.r0p _ _ (mem_children_iff.mp hk).2
  obtain rfl : k = x+m := by by_contra ne;have := anc0_e0_lt h ne;omega
  exact hk

theorem HeartMatch.last_slot (hs : standard M) (hv : Prior M) (f : HeartMatch M x i r u)
    (xl : x+u ≤ M.length) (il : i+u ≤ M.length)
    (len : ∀ t, 0 < t → t ≤ u →
      (CL (M.take (i+t)) i).length = (CL (M.take (x+t)) x).length)
    (left : CL (M.take (x+u)) x = A ++ [c]) (right : CL (M.take (i+u)) i = D ++ [d]) :
    ∃ m, 0 < m ∧ m < u ∧ c = x+m ∧ d = i+m := by
  have lc := cl_mem_children (show c ∈ CL (M.take (x+u)) x by simp [left])
  have rc := cl_mem_children (show d ∈ CL (M.take (i+u)) i by simp [right])
  rw [children_take,List.mem_filter] at lc rc
  have := (mem_children lc.1).1
  have := (mem_children rc.1).1
  have := of_decide_eq_true lc.2
  have := of_decide_eq_true rc.2
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ c)
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i ≤ d)
  have h1 := (last_before hs hv left lc.1 (by omega)).mpr le_rfl
  have h2 := (last_before hs hv right rc.1 (by omega)).mpr le_rfl
  rw [len q (by omega) (by omega),len u (by omega) le_rfl] at h2
  rw [← len m (by omega) (by omega),← len u (by omega) le_rfl] at h1
  have := (last_before hs hv right ((f.child_iff hs xl il (by omega)).mp lc.1) (by omega)).mp h1
  have := (last_before hs hv left ((f.child_iff hs xl il (by omega)).mpr rc.1) (by omega)).mp h2
  exact ⟨m,by omega,by omega,rfl,by omega⟩


#print axioms HeartMatch.last_slot
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
