import Inverse.VaultTruncate

/-! # A common hypothesis for both lower rows -/
namespace Ytosk.Inverse.Truncation
open T Forest AT0
open Principal (standard)
variable {M : Mat} {i j p : Nat} {ρ τ : Valn} {rk : Bool → Nat → Nat}


def Outputs (M : Mat) := ∀ i, i < M.length → isOT ((valuation M).o i) = true

theorem erase (hs : standard M) (hl : p+1=M.length)
    (hg : Good3 M (valuation M)) (ht : Outputs (M.take p)) :
    Good3 (M.take p) (valuation (M.take p)) ∧
      ∀ i, i < p → (valuation (M.take p)).o i ≤ (valuation M).o i ∧
        (valuation (M.take p)).v i ≤ (valuation M).v i := by
  have hs' := Sibling.take (i:=p) hs
  obtain ⟨r,hr⟩ := rk_std hs'.1 hs'.2
  have h : Data M p (valuation M) (valuation (M.take p)) r :=
    ⟨hl,hs,consistent hs.1 hs.2,hg,consistent hs'.1 hs'.2,hr,
      fun i hi => ht i (by rw [lenT hl];exact hi)⟩
  exact ⟨good h,fun _ hi => monotone h hi⟩

theorem drop (hs : standard M) (hl : p+1=M.length)
    (hg : Good3 M (valuation M)) (ht : Outputs (M.take p)) (r : Nat) :
    Horizontal.Local.Drop M r p := by
  intro _ _ _ _ _
  have hv := (erase hs hl hg ht).2
  let L := children (M.take p) r
  have he (j) (hj : j ∈ L) : j < p := by
    have := (mem_children hj).2
    rwa [lenT hl] at this
  have h₁ (t) (ht' : t ∈ L.map (valuation (M.take p)).o) : isOT t = true := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht'
    exact ht j (mem_children hj).2
  have h₂ (t) (ht' : t ∈ L.map (valuation M).o) : isOT t = true := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht'
    exact hg.ot_o j (by have := he j hj;omega)
  apply omega_le_omegaO (isOT_sumN _ h₁) (isOT_sumN _ h₂)
  refine sumN_le2 ?_ h₁ h₂
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
  exact fun j hj => (hv j (he j hj)).1

#print axioms erase
#print axioms drop
end Ytosk.Inverse.Truncation

namespace Ytosk.Inverse.Pivot
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

namespace Local
open WfQrL1 (glueQ glueQ_o_ge glueQ_v_ge glueQ_o_dep glueQ_v_dep glueQ_o_lt glueQ_v_lt)
variable {a b w μ : T}
variable (h : Case M r L d) (hn : 2 ≤ n)
include h


theorem initial_zero (hg : Good3 M (valuation M))
    (ht : Truncation.Outputs (M.take (r+L))) : initial M r L 0 = true := by
  rw [initial,decide_eq_true_eq]
  intro hp
  by_cases hL : L=1
  · exact adjacent_le h hg hp hL
  have I := h.inv
  have hl := h.len
  have hr := par_lt _ _ _ _ hp
  have h1 : r+1 < r+L := by omega
  have hs := Sibling.take (i:=r+L) h.std
  have hc := consistent h.std.1 h.std.2
  have hc' := consistent hs.1 hs.2
  obtain ⟨rk,hrk⟩ := rk_std hs.1 hs.2
  have hp₀ := child_succ h.anc hr.ne
  have hp₁ := par1_of_child hp₀ (e1_child_r hl I.r0p I.sibDec h.par (mem_children_iff.mpr ⟨by omega,hp₀⟩))
  have hv := (chg_off hl hc hg hc' hrk _ hr).2
    (v_read_not_chg hl I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h1 (.inl hp₁))
  obtain ⟨b,hb⟩ := o_psi_sub hc' (show r < (M.take (r+L)).length by rw [lenT hl];exact hr)
  rw [hv,sf_ot (hg.ot_v _ (by omega))] at hb
  have he := at_two h hg
  refine direct h hg hp (partial_step h le_rfl) ?_ ⟨_,he.trans hb⟩ ?_
  · rw [he];exact ht _ (by rw [lenT hl];exact hr)
  rw [he]
  exact ((Truncation.erase h.std hl hg ht).2 _ hr).1

#print axioms initial_zero
end Local
end Ytosk.Inverse.Pivot
