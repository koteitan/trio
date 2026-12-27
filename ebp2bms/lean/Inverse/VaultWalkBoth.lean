import Inverse.VaultWalkTrace

/-! # Both possible failures force a strictly larger output at a first return -/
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
    (hh : Earlier M (valuation M) rk i) (ht : Twins M (valuation M))
include H h hh ht

theorem argument_back (hr : Risk M p i A j x y) (hx : InArgument M p i j x y) :
    Back M (valuation M) rk i j (LimitAt (valuation M) i A j y) := by
  obtain ⟨C,he⟩ := hr.frame.pos
  have hj : j ∈ CL M i := by simp [he]
  have ho := (h.child hj).2.2
  rw [hr.output] at ho
  have ha := hidden_of hr.large.le (isOT_arg ho) hx.2.2.1 hx.2.2.2.1
  have hn : CL M j ≠ [] := by
    intro hn
    rw [leaf_y h hj hr.output hn] at ha
    exact ha
  have hc : Counted M i j := of_decide_eq_true (List.mem_filter.mp hj).2
  have hm := cl_mem_children hj
  have hl := (h.rank i h.size).2.1 j hm hc.1 hc.2
  have h₁ := start h H.std hj hr.raised hn
  have hs := (before_step h he hr.frame.order hr.output).2
  have R : Run M (valuation M) rk i j (LimitAt (valuation M) i A j y) :=
    ⟨h,H.std,ht,hh,hm,h₁,(z_le _).trans_lt hr.raised,om_le_step ho hs,
      fun t ht => (psi_le_psi_arg (z_le _)).trans (step_summands_ge ho hs t ht)⟩
  apply R.trace true j (branch_start hm h₁) hl hl
  change Hidden _ _ _ ((valuation M).o j)
  rw [hr.output,Hidden]
  exact .inr (.inl ⟨hr.raised.le,.inr ha⟩)

theorem both (hr : Risk M p i A j x y) (hx : InIndex M p i j x ∨ InArgument M p i j x y) :
    ∃ d k, Reentry M i j d k ∧ rk true k < rk true i ∧ (valuation M).v k = (valuation M).v i ∧
      psi ((valuation M).v i) (LimitAt (valuation M) i A j y) z < (valuation M).o k := by
  have hb : Back M (valuation M) rk i j (LimitAt (valuation M) i A j y) := by
    rcases hx with hx|hx
    · obtain ⟨q,d,k,hk,_⟩ := index_return H h ht hr hx
      obtain ⟨C,he⟩ := hr.frame.pos
      have hj : j ∈ CL M i := by simp [he]
      exact hk.back (sInvXJ_std H.std.1 H.std.2).1 (h.child hj).1
    exact argument_back H h hh ht hr hx
  obtain ⟨d,k,hk,hl,hv,hc⟩ := hb
  refine ⟨d,k,hk,hl,hv,lt_of_le_of_ne hc ?_⟩
  intro he
  apply hr.invalid H h hx
  rw [he];exact h.out _ (mem_children hk.2.1).2 hl

#print axioms both
end Walk
end Ytosk.Inverse.Extension

