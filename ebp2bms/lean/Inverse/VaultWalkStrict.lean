import Inverse.VaultWalkReturn

/-! # A failure at an index would give a strict comparison in the opposite direction -/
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

variable {A : List Nat} (H : Data M p) (h : Ready M (valuation M) rk i)
include h

theorem Risk.below (hr : Risk M p i A j x y) :
    Below ((valuation M).v j) (LimitAt (valuation M) i A j y) := by
  obtain ⟨C,he⟩ := hr.frame.pos
  have hj : j ∈ CL M i := by simp [he]
  have ho := (h.child hj).2.2
  rw [hr.output] at ho
  have hg := (before_step h he hr.frame.order hr.output).2
  refine ⟨(lt_Om_self _).trans_le (om_le_step ho hg),?_⟩
  intro t ht
  exact (lt_Om_self _).trans_le ((psi_le_psi_arg (z_le _)).trans
    (step_summands_ge ho hg t ht))

include H

theorem Risk.invalid (hr : Risk M p i A j x y)
    (hx : InIndex M p i j x ∨ InArgument M p i j x y) :
    isOT (psi ((valuation M).v i) (LimitAt (valuation M) i A j y) z) ≠ true := by
  intro ho
  obtain ⟨C,he⟩ := hr.frame.pos
  have hj : j ∈ CL M i := by simp [he]
  have hc := (h.child hj).2.2
  rw [hr.output] at hc
  have hb := safe_of hc ho hr.raised
  rcases hx with hx|hx
  · have hm := (mem_children (cl_mem_children hr.old)).2
    rw [lenT H.len] at hm
    have hl := retained H h he hr.frame.order hm hx.2.1 hr.raised hr.output hx.2.2.2.2 hr.large
    exact hr.large.not_ge (hb.2 hl.ne' x hx.2.2.2.2)
  exact hr.large.not_ge (hb.1 x hx.2.2.1)

theorem index_return (ht : Twins M (valuation M)) (hr : Risk M p i A j x y) (hx : InIndex M p i j x) :
    ∃ q d k, ReturnAt M (valuation M) rk i j q d k (LimitAt (valuation M) i A j y) ∧
      psi ((valuation M).v i) (LimitAt (valuation M) i A j y) z < (valuation M).o k := by
  obtain ⟨C,he⟩ := hr.frame.pos
  have hj : j ∈ CL M i := by simp [he]
  obtain ⟨h₁,h₂,_⟩ := risk_row h H.std ht hr hx
  have hl := (h.child hj).1
  obtain ⟨q,d,k,hk⟩ := returns h H.std ht (cl_mem_children hj) h₁ h₂ hl
    (hr.below h) ⟨x,hx.2.2.2.2,hr.large.le⟩
  refine ⟨q,d,k,hk,lt_of_le_of_ne hk.cmp ?_⟩
  intro hh
  apply hr.invalid H h (.inl hx)
  rw [hh]
  exact h.out _ (mem_children hk.grand).2 (hk.early.trans (hk.old.trans_lt hl))

#print axioms index_return
end Walk
end Ytosk.Inverse.Extension

