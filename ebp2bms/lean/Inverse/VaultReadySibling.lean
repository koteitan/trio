import Inverse.VaultReadyLeaf

/-! # A counted last column is smaller than or equal to every preceding sibling -/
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

theorem minimum (hj : j ∈ CL M i) (h₁ : entry M 1 j ≠ 0) (h₂ : entry M 2 j ≠ 0) :
    add (vOpt ρ (par M 1 j)) (omega one) ≤ ρ.v j := by
  have hl := (mem_children (cl_mem_children hj)).2
  let R := (children M j).map (bumpTerm M ρ j)
  have hr : ∀ t ∈ R, isOT t = true := by
    intro t ht
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
    exact h.bumps hl (h.child hj).1 h₁ h₂ c hc
  have hu : isOT (sumN (one::R)) = true := isOT_sumN _ (by
    intro t ht;rcases List.mem_cons.mp ht with rfl|ht
    · rfl
    exact hr _ ht)
  have hh : one ≤ sumN (one::R) := le_sumN_append [one] R
    (fun t ht => by rw [List.mem_singleton.mp ht];rfl) hr
  rw [(h.cons j hl).2,vRhs,if_neg h₁,if_neg h₂,sf_ot (isOT_add (h.parent_ot hj) (isOT_omega hu))]
  exact add_le_add_left _ (omega_le_omega isOT_one hu hh)

theorem below_sibling (hs : standard M) (hp : p ∈ CL M i) (hj : j ∈ CL M i)
    (hjp : j < p) (h₁ : entry M 1 p ≠ 0) :
    vOpt ρ (par M 1 p) < ρ.v j := by
  have I := ((sInvX_std' hs.1).resolve_left hs.2).toSInv
  have hj' := cl_mem_children hj
  have hp' := cl_mem_children hp
  have hji := (mem_children_iff.mp hj').2
  have hpi := (mem_children_iff.mp hp').2
  obtain ⟨A,B,he⟩ := List.mem_iff_append.mp hj'
  have hb : p ∈ B := by
    have hx := (sib_order (children_sorted _ _) he).1
    rw [he,List.mem_append,List.mem_cons] at hp'
    exact hp'.elim (fun h' => (hjp.not_gt (hx _ h')).elim) (fun h' => h'.resolve_left hjp.ne')
  have hd := sib_le I.sibDec _ _ _ he p hb
  rw [col_eq_entries,col_eq_entries,I.r0p _ _ hji,I.r0p _ _ hpi] at hd
  have hm : entry M 1 p ≤ entry M 1 j := by unfold colLe at hd;dsimp only at hd;omega
  obtain ⟨u,hu⟩ := par1_exists I.e00 I.r01 (by omega : 0 < entry M 1 p)
  have he' : (ancL M j).find? (fun d => decide (entry M 1 d < entry M 1 p)) = some u := by
    rw [par1_find,ancL_eq hpi] at hu;rw [ancL_eq hji];exact hu
  rw [hu]
  exact h.find j (mem_children hj').2 (h.child hj).1 _ u hm he'

theorem leaf_pair (hs : standard M) (hl : p+1 = M.length)
    (hp : p ∈ CL M i) (hj : j ∈ CL M i) (hjp : j < p) : ρ.o p ≤ ρ.o j := by
  obtain ⟨hX,hJ⟩ := sInvXJ_std hs.1 hs.2
  have hj' := cl_mem_children hj
  have hp' := cl_mem_children hp
  have hji := (mem_children_iff.mp hj').2
  have hpi := (mem_children_iff.mp hp').2
  obtain ⟨y,ho⟩ := o_psi_sub h.cons (mem_children hj').2
  obtain ⟨he,hv⟩ := h.leaf hp hl
  rw [he,ho,sf_ot (h.child hj).2.1,hv]
  apply psi_le_psi_z
  split_ifs with h₁ h₂
  · exact z_le _
  · rw [add_one_eq_succ (h.parent_ot hp)]
    exact succ_le_of_lt (h.below_sibling hs hp hj hjp h₁)
  have ht : entry M 1 i < entry M 1 p := by
    have := hJ _ _ h₂ hpi
    by_contra! hh
    have hnb : Counted M i p := of_decide_eq_true (List.mem_filter.mp hp).2
    apply hnb.1
    rw [col_eq_entries,bump,hX.r0p _ _ hpi,le_antisymm hh this,
      show entry M 2 p = 1 by have := hX.z2 p;omega]
  have hcol := t_child_col hX hpi (mem_children hp').2
    (by have := hX.z2 p;omega) ht hj' hjp.le
  rw [col_eq_entries,col_eq_entries,Prod.mk.injEq,Prod.mk.injEq] at hcol
  have hj1 := hcol.2.1
  rw [par1_of_child hpi ht,← par1_of_child hji (by omega)]
  exact h.minimum hj (by omega) (by rw [hcol.2.2];exact h₂)

#print axioms leaf_pair
end Ready
end Ytosk.Inverse.Extension
