import Inverse.VaultReadyScan
import Ytosk.V3C1Jump
import Ytosk.V3RPReachProof

/-! # From the preceding counted sibling to the index of an upgrade target
This path exists whether or not the target itself is counted.
-/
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

theorem empty (I : SInv M) (hj : j < M.length) (ht : topped M j = true) :
    CL M j = [] := by
  simpa using cl_nil_of_topped I.r0p I.z2 I.sibDec I.z1c I.bumpE2 le_rfl hj (by simpa)

theorem skip (he : CL M j = []) (h : ColPath M (true,j) (false,d)) :
    ColPath M (false,j) (false,d) := by
  rcases h.cases_head with hh|⟨c,hc,hp⟩
  · cases hh
  cases hc with
  | counted _ ht => simp [he] at ht
  | uncounted => exact hp

theorem previous (X : SInvX M) (hj : j ∈ children M i) (hu : upg M (j-1) = some j) :
    ∃ d ∈ CL M i, d < j ∧ (∀ e ∈ CL M i, e < j → e ≤ d) ∧
      ColPath M (true,d) (false,j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have I := X.toSInv
    obtain ⟨b,hb,he,_,hnext⟩ := jump_sib I.r0p hj hu
    have hb' := he.1
    have hj' := (mem_children hj).1
    have hjm := (mem_children hj).2
    have hm : j-1 < M.length := by omega
    have h₂ : entry M 2 (j-1) = 0 := by have := I.z2 (j-1);have := (upg_e12 hu).2;omega
    have hp : ColPath M (true,b) (false,j) := by
      rcases colReach_of_endAt X he hm with hh|⟨p,_,_,hbb,_⟩
      · exact hh.tail (.upgrade hm (upg_e12 hu).1 h₂ hu)
      have := e2_of_col hbb;omega
    have hle (e) (he : e ∈ CL M i) (hej : e < j) : e ≤ b :=
      le_of_not_gt fun h => hej.not_ge (hnext e (cl_mem_children he) h)
    by_cases hc : Counted M i b
    · exact ⟨b,List.mem_filter.mpr ⟨hb,decide_eq_true hc⟩,by omega,hle,hp⟩
    have hn : col M b ≠ bump M i := fun h =>
      no_jump_after_bump I.r0p I.z2 I.bumpE2 hb h hj hu (he.2.1 _ hb' le_rfl)
    obtain ⟨ht,ht'⟩ := (not_counted_iff hc).resolve_left hn
    obtain ⟨d,hd,hdb,hdm,hpath⟩ := ih b (by omega) hb (upg_prev_of_topped I.uat ht ht').2
    refine ⟨d,hd,by omega,?_,hpath.trans (skip (empty I (mem_children hb).2 ht') hp)⟩
    intro e he' hej
    apply hdm e he'
    exact lt_of_le_of_ne (hle e he' hej) fun heq => by
      subst e; exact hc (of_decide_eq_true (List.mem_filter.mp he').2)

theorem decreases (hr : Rk M rk) (hf : ColStep M f f') : rk f'.1 f'.2 < rk f.1 f.2 := by
  cases hf with
  | @counted i e L hi hCL =>
    have he : e ∈ CL M i := by simp [hCL]
    have hc : Counted M i e := of_decide_eq_true (List.mem_filter.mp he).2
    exact (hr _ hi).2.1 e (cl_mem_children he) hc.1 hc.2
  | uncounted hi _ => exact (hr _ hi).1
  | upgrade hi h₁ h₂ hu => exact ((hr _ hi).2.2 h₁).2.1 h₂ _ hu
  | @bump i j k J R K hi h₁ h₂ hch hb _ hk =>
    exact ((hr _ hi).2.2 h₁).2.2 h₂ j (by simp [hch]) hb k (by simp [hk])

#print axioms previous
end Walk
end Ytosk.Inverse.Extension
