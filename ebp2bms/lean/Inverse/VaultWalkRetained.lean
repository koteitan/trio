import Inverse.VaultWalkSpine

/-! # A newly changed index is retained by the parent step -/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open V3Main.SeedPF ACpF
namespace Walk
variable {f f' : ColCall} {u' : T}

theorem leaf_y (h : Ready M ρ rk i) (hj : j ∈ CL M i) (he : ρ.o j = psi (ρ.v j) y z)
    (hn : CL M j = []) : y = z := by
  have ho := o_cl_loc h.cons (mem_children (cl_mem_children hj)).2 (h.child hj).2.1
    (by simp [hn]) (by simp [hn])
  rw [hn] at ho
  exact (psi.inj (he.symm.trans ho)).2.1

theorem singleton_y (H : Data M p) (h : Ready M ρ rk i) (hj : j ∈ CL M i)
    (hh : CL M j = [p]) (h₂ : entry M 2 j = 1) (hs : ρ.v i < ρ.v j)
    (he : ρ.o j = psi (ρ.v j) y z) : y < psi (ρ.v j) y z := by
  have hp := cl_mem_children (show p ∈ CL M j by simp [hh])
  have I := H.inv
  have hl' := (mem_children (cl_mem_children hj)).2
  have hc : Counted M i j := of_decide_eq_true (List.mem_filter.mp hj).2
  have hr := (h.rank _ h.size).2.1 j (cl_mem_children hj) hc.1 hc.2
  have h' : Ready M ρ rk j := ⟨h.cons,h.rank,hl',
    fun d hd hk => h.sub d hd (hk.trans hr),fun d hd hk => h.out d hd (hk.trans hr)⟩
  have ho := o_cl_loc h.cons hl' (h.child hj).2.1
    (fun d hd => ⟨(h'.child hd).2.2,o_psi_form h.cons (mem_children (cl_mem_children hd)).2⟩)
    (by simp [hh])
  have hy := (psi.inj (he.symm.trans ho)).2.1
  have hm : p ∈ CL M j := by simp [hh]
  have hpm : entry M 2 p = 0 := by
    by_contra hn'
    have hf := (mem_children_iff.mp hp).2
    have ht := (sInvXJ_std H.std.1 H.std.2).2 p j hn' hf
    have hb : Counted M j p := of_decide_eq_true (List.mem_filter.mp hm).2
    apply hb.1
    rw [col_eq_entries,bump,I.r0p _ _ hf,le_antisymm (I.z1c _ _ h₂ hp) ht,
      show entry M 2 p = 1 by have := I.z2 p;omega]
  obtain ⟨hop,hvp⟩ := h'.leaf hm H.len
  rw [hh,List.map_singleton,sumN_singleton ⟨(h'.child hm).2.2,_,_,hop⟩,
    hop,spArg_single,step,if_neg (fun h => T.not_lt_z _ h.1),add_z_left] at hy
  have hv : ρ.v p ≤ ρ.v j := by
    rw [hvp,if_pos hpm]
    split
    · exact z_le _
    rw [add_one_eq_succ (h'.parent_ot hm)]
    exact succ_le_of_lt ((below h I hj hp h₂).trans_lt hs)
  rw [hy]
  exact (le_psi_sub hv).trans_lt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,z_lt_psi _ _ _⟩))

theorem retained (H : Data M p) (h : Ready M ρ rk i) {A C : List Nat}
    (hf : CL M i = A ++ j::C) (hd : ((CL M i).map ρ.o).Pairwise (fun a b => b ≤ a))
    (hjp : j < p) (ht : topped (M.take p) j = true)
    (hs : ρ.v i < ρ.v j) (he : ρ.o j = psi (ρ.v j) y z)
    (hx : x ∈ comps (ρ.v i) (ρ.v j)) (hl : LimitAt ρ i A j y < x) :
    y < LimitAt ρ i A j y := by
  have hj : j ∈ CL M i := by simp [hf]
  have hm := (h.child hj).2.2
  rw [he] at hm
  rcases only_last H hjp ht with hn|hh
  · have h₀ := leaf_y h hj he hn
    have hpos := (z_le _).trans_lt (lt_step (a:=ρ.v i) (B:=t2B (ρ.v i) ρ A) hm z)
    exact h₀.trans_lt hpos
  have hf' : p ∈ CL M j := by simp [hh]
  have hp := cl_mem_children hf'
  have h₂ : entry M 2 j = 1 := by
    by_contra hn
    have hz : entry M 2 j = 0 := by have := H.inv.z2 j;omega
    cases hu : upg M j with
    | none =>
      rw [simple h hj hz hu hx] at hl
      exact T.not_lt_z _ hl
    | some k =>
      rw [upward h H.std hj hs hu] at hu
      exact (mem_children hp).1.ne (leaf_of_upg_next H.inv.r0p hu _ (anc0_of_child hp)).symm
  have hy := singleton_y H h hj hh h₂ hs he
  have hbc := (before_step h hf hd he).2
  apply lt_of_lt_of_le _ ((le_app_psi hbc).trans (app_le_step (by rw [← he];exact (h.child hj).2.2) hbc))
  exact hy

#print axioms retained
end Walk
end Ytosk.Inverse.Extension
