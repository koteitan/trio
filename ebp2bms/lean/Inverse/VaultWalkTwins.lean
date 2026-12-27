import Inverse.VaultWalkForward
import Ytosk.V3SibCol

/-! # A single subscript comparison serves both the regularity and the row-two proofs -/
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

theorem twins_le (X : SInvX M) (ht : Twins M ρ) (hd : d ∈ children M i) (hj : j ∈ children M i)
    (hdj : d < j) (h₁ : entry M 1 i < entry M 1 j) (h₂ : entry M 2 j = 1) :
    ρ.v j ≤ ρ.v d := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    let L := (children M i).filter (fun e => decide (e < j))
    have hm : d ∈ L := List.mem_filter.mpr ⟨hd,decide_eq_true hdj⟩
    obtain ⟨A,k,hk⟩ := (AT0.nil_or_snoc L).resolve_left (List.ne_nil_of_mem hm)
    have hs : L.Pairwise (· < ·) := (children_sorted M i).filter _
    have hkl : k ∈ L := by simp [hk]
    have hkm := (List.mem_filter.mp hkl).1
    have hkj : k < j := of_decide_eq_true (List.mem_filter.mp hkl).2
    have hle (e) (he : e ∈ L) : e ≤ k := by
      rw [hk] at hs he
      rcases List.mem_append.mp he with he|he
      · exact ((List.pairwise_append.mp hs).2.2 e he k (by simp)).le
      exact (List.mem_singleton.mp he).le
    have he := t_child_col X (mem_children_iff.mp hj).2 (mem_children hj).2 h₂ h₁ hkm hkj.le
    have hv := ht i k j hkm hj hkj (fun e hmem he' => le_of_not_gt (fun h' =>
      he'.not_ge (hle e (List.mem_filter.mpr ⟨hmem,decide_eq_true h'⟩)))) he h₁ h₂
    rcases lt_or_eq_of_le (hle d hm) with hdk|rfl
    · rw [col_eq_entries,col_eq_entries,Prod.mk.injEq,Prod.mk.injEq] at he
      exact hv.trans (ih k hkj hkm hdk (by rw [he.2.1];exact h₁) (he.2.2.trans h₂))
    exact hv

theorem subs (h : Ready M ρ rk i) (hs : standard M) (ht : Twins M ρ)
    (hd : d ∈ CL M i) (hj : j ∈ CL M i) (hdj : d < j) : ρ.v j ≤ ρ.v d := by
  by_cases hu : upg M j = some (j+1)
  · exact next_le h hs ht hd hj hdj hu
  by_cases h₂ : entry M 2 j = 0
  · exact flat h hs hd hj hdj hu h₂
  have X := (sInvXJ_std hs.1 hs.2).1
  exact twins_le X ht (cl_mem_children hd) (cl_mem_children hj) hdj (row_two hs hj h₂)
    (by have := X.z2 j;omega)

theorem upgrade_order (hs : standard M) (hg : Good3 M ρ) (hc : Cons M ρ)
    (ht : Twins M ρ) : UpgSibV M ρ := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  obtain ⟨rk,hk⟩ := rk_std hs.1 hs.2
  have hw : SibColW M ρ := by
    apply sibColW_of_U X hc hg
    intro p d j hd hj hdj hn he hb hnc
    have hu : isUpg M j = true ∨ isUpg M d = true := by
      by_contra! hh
      exact hnc ⟨⟨hb,fun h' => hh.2 h'.1⟩,⟨by rwa [← he],fun h' => hh.1 h'.1⟩⟩
    have hup (n) (h : isUpg M n = true) : entry M 2 n = 1 := by
      obtain ⟨k,_,hk⟩ := List.any_eq_true.mp h
      have hv : upg M k = some n := of_decide_eq_true hk
      obtain ⟨_,_,_,hc,_⟩ := upg_spec hv
      have := e2_of_col hc;have := X.z2 n;omega
    have h₂ : entry M 2 j = 1 := by
      rcases hu with hu|hu
      · exact hup _ hu
      rw [← show entry M 2 d = entry M 2 j from congrArg (fun c => c.2.2) he]
      exact hup _ hu
    have h₁ := J j p (by omega) (mem_children_iff.mp hj).2
    refine ht p d j hd hj hdj hn he (lt_of_le_of_ne h₁ ?_) h₂
    intro h
    apply hb
    rw [he,col_eq_entries,bump,X.r0p _ _ (mem_children_iff.mp hj).2,h,h₂]
  exact upgSibV_of_hard X J (S1_std hs.1) hc hk hg (upgSibVHard_of_col X J hc hk hg hw)

#print axioms subs
#print axioms upgrade_order
end Walk
end Ytosk.Inverse.Extension
