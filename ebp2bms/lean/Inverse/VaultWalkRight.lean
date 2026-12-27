import Inverse.VaultWalkNarrow

/-! # Forward upgrades have no nonzero component visible at the parent -/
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

theorem right (h : Ready M ρ rk i) (hs : standard M) (ht : Twins M ρ)
    (hj : j ∈ CL M i) (hu : upg M j = some (j+1)) (hx : x ∈ comps (ρ.v i) (ρ.v j)) : x = z := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  obtain ⟨m,k,ha⟩ := anchor X hu
  have hp := (mem_children_iff.mp (cl_mem_children hj)).2
  have hmi := anc0_par ha.above ha.earlier.ne hp
  have hmi' := lt_of_lt_of_le (mem_children ha.left).1 hmi.le
  have hmi'' := (anc0_of_child ha.left).trans hmi
  have hmj := (mem_children (cl_mem_children hj)).2
  have hl := (le1_window hmj (anc0_of_par M 1 _ _ ha.par)).mp
    (le1_par1_up ⟨hmi'.trans h.size,hmi'.trans h.size,.refl⟩ ha.par hmj)
  have hg := (le1_window h.size hmi'').mpr
    (fun d hd he hn => hl d hd (he.trans (anc0_of_child (cl_mem_children hj))) hn)
  have hi := strict_guard h hg hmi'.ne' (h.rank _ h.size).1
  have h₁ := (upg_e12 hu).1
  have h₂ : entry M 2 j = 0 := by have := X.z2 j;have := (upg_e12 hu).2;omega
  have hr := (((h.rank j hmj).2.2 h₁).2.1 h₂ _ hu).trans (h.child hj).1
  have he := ha.eq.symm.trans ha.shape
  have h₃ : entry M 1 m < entry M 1 (j+1) := by rw [e1_of_col he];exact par1_entry_lt ha.par
  have h₄ : entry M 2 (j+1) = 1 := by have := X.z2 (j+1);have := e2_of_col he;omega
  rw [upgraded h hmj (h.child hj).1 h₁ h₂ hu] at hx
  exact narrow_comps (h.sub _ (mem_children ha.right).2 hr)
    (narrow h hs ht ha.right h₃ h₄ hr) hi hx

theorem risk_row (h : Ready M (valuation M) rk i) (hs : standard M) (ht : Twins M (valuation M))
    {A : List Nat} (hr : Risk M p i A j x y) (hx : InIndex M p i j x) :
    entry M 1 i < entry M 1 j ∧ entry M 2 j = 1 ∧ upg M j = none := by
  obtain ⟨C,he⟩ := hr.frame.pos
  have hj : j ∈ CL M i := by simp [he]
  have hu : upg M j = none := by
    cases hg : upg M j with
    | none => rfl
    | some k =>
      have he := upward h hs hj hr.raised hg
      subst k
      exact (hr.large.not_ge (by rw [right h hs ht hj hg hx.2.2.2.2];exact z_le _)).elim
  have h₂ := hx.2.2.2.1.resolve_right (fun hn => hn hu)
  exact ⟨row_two hs hj h₂,by have := (sInvXJ_std hs.1 hs.2).1.z2 j;omega,hu⟩

#print axioms right
#print axioms risk_row
end Walk
end Ytosk.Inverse.Extension

