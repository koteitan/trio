import Inverse.VaultReturnOpeningExit

/-! # Later high siblings lie below the level of the upgrade source -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Opened.later (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (f : Opened M i c u) (hz : entry M 2 i = 0) (mid : entry M 1 u = entry M 1 i+1)
    (branch : HighBranch M i (b-1)) (l : u+1 < b) (hl : b < M.length)
    (lt : (valuation (M.take b)).v u < (valuation (M.take b)).v c)
    (hk : k ∈ CL (M.take b) i) (ck : c < k) :
    (valuation (M.take b)).v k ≤ (valuation (M.take b)).v u := by
  obtain ⟨child,jump⟩ := f.exit H.std hv hz mid branch l hl lt
  have := H.len
  have := f.old
  have := (mem_children f.child).1
  have mem := cl_mem_children hk
  rw [children_take,List.mem_filter] at mem
  have kb : k < b := of_decide_eq_true mem.2
  have uk : u+1 ≤ k := by
    by_contra! bad
    have ha := anc0_of_child (f.leaf H.std (by omega)).1
    exact not_anc_sib f.child mem.1 ck.ne (anc_between ha _ ck.le (by omega))
  rw [left_jump H.std hv hl l jump]
  rcases uk.lt_or_eq with lt'|e
  · have stable : (valuation (M.take b)).v (u+1) = (valuation (M.take p)).v (u+1) := by
      apply stable_jump H.std hv child (by simpa) l (by omega) (by omega)
      intro e he le
      obtain ⟨A,B,eq⟩ := List.append_of_mem hk
      have ord := cl_sorted (M.take b) i
      rw [eq] at he ord
      have ea := (List.mem_append.mp he).resolve_right (fun hm => by
        rcases List.mem_cons.mp hm with rfl|hm
        · omega
        have := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ hm
        omega)
      have loc : CL ((M.take p).take b) i = A ++ k::B := by
        rw [List.take_take,min_eq_left (by omega)];exact eq
      obtain ⟨_,_,same,_⟩ := extend (Sibling.take H.std) (prior_part hv p)
        (by rw [List.length_take];omega) loc
      rw [List.take_take,min_eq_left (by omega)] at same
      obtain ⟨D,E,rfl⟩ := List.append_of_mem ea
      rw [List.map_append,List.map_cons,List.map_append,List.map_cons] at same
      exact (prefix_slot same (by simp)).2.le
    have st := Sibling.take (i:=p) H.std
    have X := (sInvXJ_std st.1 st.2).1
    obtain ⟨high,top⟩ := branch.high _ mem.1 (by omega)
    rw [stable]
    apply (prior_v_le H.std hv kb (by omega : b ≤ p) (by omega)).trans
    exact twins_le X ht (by rw [children_take,List.mem_filter];exact ⟨child,decide_eq_true (by omega)⟩)
      (by rw [children_take,List.mem_filter];exact ⟨mem.1,decide_eq_true (by omega)⟩) lt'
      (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
      (by rw [entry_take M 2 (by omega),top])
  rw [e]


#print axioms Opened.later
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
