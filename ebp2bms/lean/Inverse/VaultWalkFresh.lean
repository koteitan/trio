import Inverse.VaultWalkStored

/-! # A newly counted older child has at most the new leaf to count -/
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

theorem fresh (H : Data M p) (hj : j ∈ CL M i) (hn : j ∉ CL (M.take p) i)
    (hp : p ∈ children M j) :
    upg M (j-1) = some j ∧ (CL M j = [] ∨ CL M j = [p]) := by
  have I := H.inv
  have hjp := (mem_children hp).1
  have hij := (mem_children (cl_mem_children hj)).1
  have ht : ¬ Counted (M.take p) i j := by
    intro ht
    apply hn
    refine List.mem_filter.mpr ⟨?_,decide_eq_true ht⟩
    rw [children_take];exact List.mem_filter.mpr ⟨cl_mem_children hj,decide_eq_true hjp⟩
  have hc : Counted M i j := of_decide_eq_true (List.mem_filter.mp hj).2
  have hb : col (M.take p) j ≠ bump (M.take p) i := by
    rw [col_take M hjp,bump_take M (hij.trans hjp)];exact hc.1
  obtain ⟨hu,hT⟩ := (not_counted_iff ht).resolve_left hb
  have hl := H.len
  have hU := UAT_take I.r0p I.z2 I.sibDec I.z1c I.uab p
  have hu' := (upg_prev_of_topped hU hu hT).2
  refine ⟨(upg_of_take hu').2,?_⟩
  have he := cl_nil_of_topped I.r0p I.z2 I.sibDec I.z1c I.bumpE2 (by omega : p ≤ M.length) hjp hT
  have hall (c) (hc : c ∈ CL M j) : c = p := by
    have hcm := (mem_children (cl_mem_children hc)).2
    by_contra hn'
    have hcp : c < p := by omega
    have hpc : p ∉ children M c := by
      intro hh
      have := (mem_children_iff.mp hh).2
      rw [(mem_children_iff.mp hp).2] at this
      cases this;exact Nat.lt_irrefl _ (mem_children (cl_mem_children hc)).1
    have hh : c ∈ CL (M.take p) j := by
      refine List.mem_filter.mpr ⟨?_,decide_eq_true (cnt_take_of_M hl hjp hcp hpc
        (of_decide_eq_true (List.mem_filter.mp hc).2))⟩
      rw [children_take];exact List.mem_filter.mpr ⟨cl_mem_children hc,decide_eq_true hcp⟩
    rw [he] at hh;contradiction
  have hs := cl_sorted M j
  cases he' : CL M j with
  | nil => exact .inl rfl
  | cons c C =>
    rw [he'] at hall hs
    have hcp := hall c (by simp)
    have hC : C = [] := List.eq_nil_iff_forall_not_mem.mpr fun d hd =>
      (List.pairwise_cons.mp hs).1 d hd |>.ne (hcp.trans (hall d (by simp [hd])).symm)
    simp [hcp,hC]

theorem below (h : Ready M ρ rk i) (I : SInv M) (hj : j ∈ CL M i) (hp : p ∈ children M j)
    (h₂ : entry M 2 j = 1) :
    vOpt ρ (par M 1 p) ≤ ρ.v i := by
  cases he : par M 1 p with
  | none => exact z_le _
  | some m =>
    have hpi := (mem_children_iff.mp hp).2
    have hji := (mem_children_iff.mp (cl_mem_children hj)).2
    have ht := I.z1c j p h₂ hp
    rw [par1_find,ancL_eq hpi,List.find?_cons,decide_eq_false ht.not_gt,
      ancL_eq hji,List.find?_cons] at he
    by_cases hm : entry M 1 i < entry M 1 p
    · simp only [decide_eq_true hm] at he;cases he;exact le_rfl
    simp only [decide_eq_false hm] at he
    exact (h.find i h.size (h.rank i h.size).1 _ m (by omega) he).le

#print axioms fresh
end Walk
end Ytosk.Inverse.Extension
