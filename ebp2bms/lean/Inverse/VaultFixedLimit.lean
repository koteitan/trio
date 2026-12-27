import Inverse.VaultIsolate
import Ytosk.V3ALbCTerm
import Ytosk.V3T2SeedRes

/-! # A fixed upper bound for the row-two recursion -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace CountedRoot
open ALbC

variable {V B W S X : T}

theorem below (hb : isOT B = true) (hw : isOT (psi (succ V) W z) = true)
    (hs : succ V < S) (hB : ∀ q ∈ summands B, psi S z z ≤ q)
    (hy : W < app B (psi S z z)) :
    step V B (succ V) W z < app B (psi S z z) := by
  have hc : psi (succ V) W z < psi S z z := psi_lt_psi_z_iff.mpr (.inl hs)
  by_cases h : B < W
  · rw [step,if_pos ⟨h,psi_lt_psi_z_iff.mpr (.inl (lt_succ_self V))⟩,H_eq hw]
    apply app_lt_of_lt_hi (θ:=psi S z z)
    · refine lt_of_le_of_lt ?_ hy
      exact (le_app_self _ _).trans_eq (split_app _ _)
    · intro q hq
      rw [summands_app] at hq
      rcases List.mem_append.mp hq with hq|hq
      · exact not_lt_of_ge (hB q hq)
      simp [summands] at hq
      exact not_lt_of_ge (le_of_eq hq.symm)
    split
    · exact .inl rfl
    exact .inr hc
  rw [step_app_leaf hb h (fun hne => le_trans hc.le (hB _ (last_mem_summands hne)))]
  exact app_lt_app_left B hc

theorem fixed (hv : isOT V = true) (he : S = add V (psi z one z))
    (hf : sh V (succ V) B = B) :
    sh V (succ V) (app B (psi S z z)) = app B (psi S z z) := by
  have h : V < S := by rw [he];simpa [natT,app_z_right] using app_natT_lt_add_w V 0
  rw [sh_app,hf,sh_psi_gt h,sh_z,he,shf_add hv (isOT_succ hv) (lt_succ_self V) hv
    (by rfl) le_rfl,shf_self,sh_psi_le (T.not_lt_z V),sh_z,← add_one_eq_succ hv,add_assoc']
  rfl

theorem upper (hv : isOT V = true) (hb : isOT B = true)
    (he : S = add V (psi z one z)) (hf : sh V (succ V) B = B)
    (hB : ∀ q ∈ summands B, psi S z z ≤ q)
    (hx : isOT (app B (psi S z z)) = true)
    (hw : isOT (psi (succ V) W z) = true) (hy : W < app B (psi S z z))
    (hot : ∀ n, isOT (psi V (seqS V B W n) z) = true) (n : Nat) :
    seqS V B W n < app B (psi S z z) := by
  have hs : succ V < S := by rw [he];exact app_natT_lt_add_w V 1
  induction n with
  | zero => exact below hb hw hs hB hy
  | succ n ih =>
    rw [seqS]
    have h := isOT_shTop hv (isOT_succ hv) (lt_succ_self V) (hot n) le_rfl
    rw [shf_self] at h
    apply below hb h hs hB
    have hu := sh_lt_sh hv (isOT_succ hv) (lt_succ_self V).le (isOT_arg (hot n)) hx ih
    rwa [fixed hv he hf] at hu

#print axioms upper
end CountedRoot
end Ytosk.Inverse.ThirdRow
