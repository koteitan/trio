import Inverse.VaultWalkRow
import Ytosk.WfH7W2Sib

/-! # Different sibling columns compare strictly unless the right one points forward -/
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

theorem forward (hs : standard M) (hj : j ∈ children M i)
    (hu : upg M j = some (j+1)) :
    entry M 1 j ≤ entry M 1 i ∧ CL M j = [] := by
  have I := (sInvXJ_std hs.1 hs.2).1.toSInv
  constructor
  · by_contra! he
    have hp := (mem_children_iff.mp hj).2
    obtain ⟨m,hm,hk⟩ := upg_target_par0 I.r0p hu
    rw [par1_of_child hp he] at hm;cases hm
    have hk' := mem_children_iff.mpr ⟨upg_succ_lt hu,hk⟩
    have hh := AC2.sib_le_lt I.sibDec hj hk' (Nat.lt_succ_self _)
    obtain ⟨m,_,_,hcol,_⟩ := upg_spec hu
    have h₂ : entry M 2 j = 0 := by have := I.z2 j;have := (upg_e12 hu).2;omega
    rw [col_eq_entries,col_eq_entries,I.r0p _ _ hp,I.r0p _ _ hk,e1_of_col hcol,e2_of_col hcol,h₂] at hh
    unfold colLe at hh;dsimp only at hh;omega
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  exact (mem_children (cl_mem_children he)).1.ne
    (leaf_of_upg_next I.r0p hu _ (anc0_of_child (cl_mem_children he))).symm

theorem different (h : Ready M ρ rk i) (hs : standard M)
    (hd : d ∈ CL M i) (hj : j ∈ CL M i) (hdj : d < j)
    (hu : upg M j ≠ some (j+1)) (hne : col M d ≠ col M j) : ρ.v j < ρ.v d := by
  have I := (sInvXJ_std hs.1 hs.2).1.toSInv
  have hpd := (mem_children_iff.mp (cl_mem_children hd)).2
  have hpj := (mem_children_iff.mp (cl_mem_children hj)).2
  have hh := AC2.sib_le_lt I.sibDec (cl_mem_children hd) (cl_mem_children hj) hdj
  rw [col_eq_entries,col_eq_entries,I.r0p _ _ hpj,I.r0p _ _ hpd] at hh hne
  unfold colLe at hh
  dsimp only at hh
  by_cases he : entry M 1 j < entry M 1 d
  · exact row_drop h hs hd hj he hu
  have h₁ : entry M 1 j = entry M 1 d := by omega
  have hneq : entry M 2 d ≠ entry M 2 j := fun he => hne (by rw [h₁,he])
  have hd₂ : entry M 2 d ≠ 0 := by omega
  have hj₂ : entry M 2 j = 0 := by have := I.z2 d;omega
  have hd₁ := row_two hs hd hd₂
  have hj₁ : entry M 1 i < entry M 1 j := by omega
  have hv := h.minimum hd (by omega) hd₂
  rw [par1_of_child hpd hd₁] at hv
  have hpm := par1_of_child hpj hj₁
  have hjm := (mem_children (cl_mem_children hj)).2
  cases hk : upg M j with
  | none =>
    have hot := h.sub _ h.size (h.rank _ h.size).1
    rw [(h.cons _ hjm).2,vRhs,if_neg (by omega : entry M 1 j ≠ 0),if_pos hj₂,hpm,hk]
    change sf (add (ρ.v i) one) < _
    rw [sf_ot (isOT_add hot isOT_one)]
    exact lt_of_lt_of_le (add_lt_add_left _ (by decide : one < omega one)) hv
  | some k =>
    obtain ⟨m,hm,hk',_,he'|⟨ha,hkj⟩⟩ := upg_facts hk
    · exact (hu (by rwa [he'] at hk)).elim
    rw [hpm] at hm;cases hm
    have := (anc0_par ha hkj.ne hpj).le
    have := par_lt _ _ _ _ hk'
    omega

theorem flat (h : Ready M ρ rk i) (hs : standard M)
    (hd : d ∈ CL M i) (hj : j ∈ CL M i) (hdj : d < j)
    (hu : upg M j ≠ some (j+1)) (hj₂ : entry M 2 j = 0) : ρ.v j ≤ ρ.v d := by
  by_cases he : col M d = col M j
  · have I := (sInvXJ_std hs.1 hs.2).1.toSInv
    have hpd := (mem_children_iff.mp (cl_mem_children hd)).2
    have hpj := (mem_children_iff.mp (cl_mem_children hj)).2
    have hjm := (mem_children (cl_mem_children hj)).2
    have hdm := (mem_children (cl_mem_children hd)).2
    by_cases h₁ : entry M 1 j = 0
    · rw [(h.cons _ hjm).2,vRhs,if_pos h₁];exact z_le _
    cases hk : upg M j with
    | none =>
      have hv := h.below_sibling hs hj hd hdj h₁
      rw [(h.cons _ hjm).2,vRhs,if_neg h₁,if_pos hj₂,hk]
      change sf (add (vOpt ρ (par M 1 j)) one) ≤ _
      rw [add_one_eq_succ (h.parent_ot hj),sf_ot (isOT_succ (h.parent_ot hj))]
      exact succ_le_of_lt hv
    | some k =>
      have hkj : k < j := by
        obtain ⟨_,_,_,_,hh|hh⟩ := upg_spec hk
        · exact (hu (by rwa [hh] at hk)).elim
        exact hh.2
      have hd' := WfH7W2.upg_eq_of_sib_col I hpd hpj hdj he hk hkj
      rw [upgraded h hjm (h.child hj).1 h₁ hj₂ hk,upgraded h hdm (h.child hd).1
        (upg_e12 hd').1 (by have := I.z2 d;have := (upg_e12 hd').2;omega) hd']
  exact (different h hs hd hj hdj hu he).le

#print axioms different
#print axioms flat
end Walk
end Ytosk.Inverse.Extension
