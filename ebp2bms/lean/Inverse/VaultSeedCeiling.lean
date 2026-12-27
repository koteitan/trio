import Inverse.VaultSeedPrefix

/-! # The two normalization steps below a shifted upper bound -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Indirect
variable (h : Case M r L) (hp : par M 0 (r+L) = some q) (hne : q ≠ r)
  (hg : Good3 M (valuation M)) (hn : 2 ≤ n)
include h hp hne



variable {V S B W Z U : T}
omit h hp hne in
theorem ceiling (ho : isOT (psi S W z) = true)
    (hh : AllGeT (psi (succ S) z z) U) (hle : W ≤ U) : H S W ≤ U := by
  rcases hle.eq_or_lt with rfl|hl
  · rw [H_of_high (isOT_sub ho) hh]
  rw [H_eq ho]
  apply le_of_lt
  refine app_lt_of_lt_hi (lt_of_le_of_lt ((le_app_self _ _).trans_eq (split_app _ _)) hl) hh ?_
  split
  · exact .inl rfl
  exact .inr (psi_lt_psi_z_iff.mpr (.inl (lt_succ_self _)))

omit h hp hne in
theorem ceiling_pair (hv : isOT V = true) (hs : isOT S = true) (hvs : V < S)
    (hn : B ≠ z) (hb : isOT B = true) (hz : isOT Z = true) (hl : Z ≤ B)
    (ho : isOT (psi S (sh V S Z) z) = true)
    (hw : W = step S z S (sh V S Z) z)
    (hw' : isOT (psi S W z) = true)
    (hh : ∀ t ∈ summands B, psi S W z ≤ t) :
    step V B S W z ≤ sh V S B ∨ step V B S W z = app B (psi S W z) := by
  by_cases h : B < W
  · left
    have ht : AllGeT (psi (succ S) z z) (sh V S B) := by
      apply G.allGe_sh hv hs hvs hb
      intro t hm
      refine not_lt_of_ge (le_trans ?_ (hh t hm))
      rcases (z_le W).eq_or_lt with he|he
      · rw [← he]
      exact le_of_lt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,he⟩))
    rw [step,if_pos ⟨h,psi_lt_psi_z_iff.mpr (.inl hvs)⟩]
    apply ceiling hw' ht
    by_cases he : sh V S Z = z
    · rw [hw,he] at h ⊢
      change B < psi S z z at h
      have hq : psi S W z ≤ B := by
        cases B with
        | z => contradiction
        | psi a b c => exact (hh (psi a b z) List.mem_cons_self).trans (le_app_self _ c)
      have hW := (z_le B).trans_lt (show B < W from by rw [hw,he];exact h)
      have hle : psi S z z ≤ B :=
        (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hW⟩)).le.trans (hq)
      exact (h.not_ge hle).elim
    have hy := (z_le _).lt_of_ne (Ne.symm he)
    rw [hw,step,if_pos ⟨hy,psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hy⟩)⟩]
    exact ceiling ho ht (sh_le_sh hv hs hvs.le hz hb hl)
  right
  rw [step,if_neg (fun ht => h ht.1),step_add hh]

#print axioms ceiling_pair

end Indirect
end Ytosk.Inverse.ThirdRow

