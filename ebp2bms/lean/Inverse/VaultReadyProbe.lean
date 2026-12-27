import Inverse.VaultReadySibling

/-! # Remaining local comparisons involve only previously existing columns -/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Data
variable (h : Data M p)
include h

theorem parent (hr : Ready M (valuation M) rk i)
    (ho : Edges (M.take p) (valuation (M.take p))) (ht : Probe M p i) :
    Parent M (valuation M) i := by
  constructor
  · intro A j C he
    have hj : j ∈ CL M i := by simp [he]
    by_cases hl : j = p
    · subst j;exact hr.leaf_edge hj h.len A
    by_cases hh : j ∈ CL (M.take p) i ∧ (valuation (M.take p)).o j = (valuation M).o j
    · exact h.inherit_same he ho hh.1 hh.2
    by_cases hv : (valuation M).v i < (valuation M).v j
    · exact ht.2 _ _ _ he (h.candidate he hl hh) hv
    intro s y hy hs
    obtain ⟨u,hu⟩ := o_psi_sub hr.cons (mem_children (cl_mem_children hj)).2
    rw [sf_ot (hr.child hj).2.1,hy] at hu
    exact (hv (by rwa [← (T.psi.inj hu).1])).elim
  apply neighbors
  intro A a j C he
  have ha : a ∈ CL M i := by simp [he]
  have hj : j ∈ CL M i := by simp [he]
  have hs := cl_sorted M i
  rw [he] at hs
  have haj := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 j (by simp)
  by_cases hl : j = p
  · subst j;exact hr.leaf_pair h.std h.len hj ha haj
  by_contra! hh
  have hgt := h.increased ha hj haj hh
  have he' : CL M i = (A ++ [a]) ++ j::C := by rw [he];simp
  exact hh.not_ge (ht.1 _ _ _ _ he (h.candidate he' hl (fun hn => (hgt hn.1).ne hn.2)) hgt)

#print axioms parent
end Data
end Ytosk.Inverse.Extension
