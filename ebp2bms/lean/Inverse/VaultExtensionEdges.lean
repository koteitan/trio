import Inverse.VaultExtensionSafe

/-! # Propagation of the edge conditions under a one-column extension -/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

def Edge (ρ : Valn) (i : Nat) (A : List Nat) (j : Nat) :=
  ∀ s y, ρ.o j = psi s y z → Safe (ρ.v i) (t2B (ρ.v i) ρ A) s y

def Edges (M : Mat) (ρ : Valn) :=
  ∀ i A j C, CL M i = A ++ j::C → Edge ρ i A j

def Candidate (M : Mat) (p i j : Nat) (C : List Nat) :=
  j < p ∧ ((C = [] ∧ p ∈ children M j ∧ j ∉ CL (M.take p) i) ∨
    (C.length ≤ 1 ∧ j ∈ CL (M.take p) i ∧ ChgX M p true j ∧
      (valuation (M.take p)).o j ≠ (valuation M).o j))

theorem before {A C : List Nat} (he : CL M i = A ++ j::C) :
    (CL M i).filter (fun d => decide (d < j)) = A := by
  obtain ⟨hl,hr⟩ := sib_order (cl_sorted M i) he
  have hA : A.filter (fun d => decide (d < j)) = A :=
    List.filter_eq_self.mpr (fun d hd => decide_eq_true (hl d hd))
  have hC : C.filter (fun d => decide (d < j)) = [] :=
    List.filter_eq_nil_iff.mpr (fun d hd h => (hr d hd).not_gt (of_decide_eq_true h))
  rw [he,List.filter_append,hA,List.filter_cons,hC];simp

namespace Data
variable (h : Data M p)
include h

theorem candidate {A C : List Nat} (hh : CL M i = A ++ j::C) (hj : j ≠ p)
    (hn : ¬ (j ∈ CL (M.take p) i ∧ (valuation (M.take p)).o j = (valuation M).o j)) :
    Candidate M p i j C := by
  have hl := h.len
  have hm : j ∈ CL M i := by simp [hh]
  obtain ⟨hij,hjl⟩ := mem_children (cl_mem_children hm)
  have hjp : j < p := by omega
  have hc (c) (hc : c ∈ C) : j < c ∧ c ∈ CL M i :=
    ⟨(sib_order (cl_sorted _ _) hh).2 c hc,by simp [hh,hc]⟩
  refine ⟨hjp,?_⟩
  by_cases ht : j ∈ CL (M.take p) i
  · right
    have hd : ChgX M p true j := by
      by_contra hd;exact hn ⟨ht,((h.agree hjp).1 hd).symm⟩
    refine ⟨?_,ht,hd,fun he => hn ⟨ht,he⟩⟩
    rcases C with _|⟨c,_|⟨d,D⟩⟩
    · simp
    · simp
    obtain ⟨hjc,hc'⟩ := hc c (by simp)
    have hcd : c < d := by
      have hs := cl_sorted M i
      rw [hh] at hs
      exact (List.pairwise_cons.mp (List.pairwise_cons.mp
        (List.pairwise_append.mp hs).2.1).2).1 d (by simp)
    exact (h.unchanged ht (h.old hc' (hc d (by simp)).2 hcd) hjc hd).elim
  left
  refine ⟨List.eq_nil_iff_forall_not_mem.mpr (fun c he =>
    ht (h.old hm (hc c he).2 (hc c he).1)),?_,ht⟩
  by_contra he
  apply ht
  refine List.mem_filter.mpr ⟨?_,decide_eq_true (cnt_take_of_M hl (by omega) hjp he
    (of_decide_eq_true (List.mem_filter.mp hm).2))⟩
  rw [children_take];exact List.mem_filter.mpr ⟨cl_mem_children hm,decide_eq_true hjp⟩

theorem inherit_same {A C : List Nat} (he : CL M i = A ++ j::C)
    (ho : Edges (M.take p) (valuation (M.take p)))
    (ht : j ∈ CL (M.take p) i) (heq : (valuation (M.take p)).o j = (valuation M).o j) :
    Edge (valuation M) i A j := by
  have I := h.inv
  have hl := h.len
  have hj : j ∈ CL M i := by simp [he]
  obtain ⟨hij,hjl⟩ := mem_children (cl_mem_children hj)
  have hi : i < p := by omega
  have hv : (valuation M).v i = (valuation (M.take p)).v i := by
    apply (h.agree hi).2
    intro hd
    exact ((chg_struct hl I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hd).1 rfl hi).2.1 j
      (cl_mem_children ht) (of_decide_eq_true (List.mem_filter.mp ht).2)
  obtain ⟨K,R,hk⟩ := List.mem_iff_append.mp ht
  obtain ⟨D,hD⟩ := cl_prefix hl I.r0p I.z2 I.sibDec I.z1c I.uat hi
  rw [hk,List.append_assoc,List.cons_append] at hD
  have hh := (before he).symm.trans (before hD)
  subst K
  have hm : A.map (valuation M).o = A.map (valuation (M.take p)).o := by
    apply List.map_congr_left
    intro d hd
    have hdj := (sib_order (cl_sorted _ _) he).1 d hd
    have hd' : d ∈ CL (M.take p) i := by simp [hk,hd]
    exact (h.agree (by omega : d < p)).1 (h.unchanged hd' ht hdj)
  intro s y hy
  rw [hv,t2B,hm]
  exact ho i A j R hk s y (heq.trans hy)

#print axioms candidate
#print axioms inherit_same
end Data
end Ytosk.Inverse.Extension
