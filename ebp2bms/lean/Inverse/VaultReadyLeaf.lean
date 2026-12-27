import Inverse.VaultReadyParent

/-! # A newly appended leaf always satisfies the component test -/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Ready
variable (h : Ready M ρ rk i)
include h

theorem child (hj : j ∈ CL M i) :
    rk false j < rk true i ∧ isOT (ρ.v j) = true ∧ isOT (ρ.o j) = true := by
  have hc := cl_mem_children hj
  have hl := (mem_children hc).2
  have ht : Counted M i j := of_decide_eq_true (List.mem_filter.mp hj).2
  have hlt := (h.rank i h.size).2.1 j hc ht.1 ht.2
  have hv := (h.rank j hl).1.trans hlt
  exact ⟨hv,h.sub j hl hv,h.out j hl hlt⟩

theorem parent_ot (hj : j ∈ CL M i) : isOT (vOpt ρ (par M 1 j)) = true := by
  cases he : par M 1 j with
  | none => rfl
  | some m =>
    have hjm := (mem_children (cl_mem_children hj)).2
    have hm := par_lt _ _ _ _ he
    have h1 : entry M 1 j ≠ 0 := by have := par1_entry_lt he;omega
    exact h.sub m (by omega) ((((h.rank j hjm).2.2 h1).1 m he).trans (h.child hj).1)

theorem leaf (hp : p ∈ CL M i) (hl : p+1 = M.length) :
    ρ.o p = psi (ρ.v p) z z ∧
    ρ.v p = if entry M 1 p = 0 then z else
      add (vOpt ρ (par M 1 p)) (if entry M 2 p = 0 then one else omega one) := by
  have hpm := (mem_children (cl_mem_children hp)).2
  have hv := (h.child hp).2.1
  have hu : upg M p = none := by
    cases he : upg M p with
    | none => rfl
    | some k => have := upg_lt_len he;omega
  constructor
  · rw [(h.cons p hpm).1,oRhs,children_last_nil hl]
    exact sf_ot (isOT_psi_zz hv)
  rw [(h.cons p hpm).2,vRhs,children_last_nil hl,hu]
  split_ifs
  · rfl
  · exact sf_ot (isOT_add (h.parent_ot hp) isOT_one)
  exact sf_ot (isOT_add (h.parent_ot hp) (isOT_omega isOT_one))

theorem leaf_edge (hp : p ∈ CL M i) (hl : p+1 = M.length) (A : List Nat) :
    Edge ρ i A p := by
  have ho := h.leaf hp hl
  have hv := h.parent_ot hp
  have hu := h.ancestor (mem_children_iff.mp (cl_mem_children hp)).2
  intro s y he
  obtain ⟨rfl,rfl,_⟩ := T.psi.inj (he.symm.trans ho.1)
  intro hs
  refine ⟨by simp [comps],fun _ g hg => ?_⟩
  have hlt : g ≤ one := by
    rw [ho.2] at hg
    split at hg
    · simp [comps] at hg
    rcases comps_add _ _ _ _ hg with hh|hh
    · rw [comps_nil_of_le hv hu] at hh;contradiction
    by_cases hh' : lt z (ρ.v i) = true
    · split at hh
      · simp [one,comps,hh'] at hh
      change g ∈ comps (ρ.v i) (psi z one z) at hh
      simp [comps,hh'] at hh
    split at hh
    · simp [one,comps,hh'] at hh
      subst g;exact z_le _
    change g ∈ comps (ρ.v i) (psi z one z) at hh
    simp [comps,one,hh'] at hh
    rcases hh with rfl|rfl
    · exact le_rfl
    exact z_le _
  have hh := lt_step (a:=ρ.v i) (B:=t2B (ρ.v i) ρ A) (isOT_psi_zz (h.child hp).2.1) z
  exact hlt.trans (one_le_of_ne_z (lt_of_le_of_lt (z_le _) hh).ne')

#print axioms leaf_edge
end Ready
end Ytosk.Inverse.Extension
