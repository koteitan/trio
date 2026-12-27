import Inverse.VaultOrderStep

/-! # Regularity implies sibling order and the full inverse criterion -/
namespace Ytosk.Inverse.OrderProof
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

variable (good : Regular)

theorem base (n : Nat) : Twins (expand SRO n) (valuation (expand SRO n)) := by
  obtain ⟨ρ,rk,I,_⟩ := hBaseR n
  have hs : standard (expand SRO n) := ⟨.exp _ .sro,expand_ne_SRO .sro _⟩
  have J := WfExQ1.Inv3V2.toV3 I
  have ha := agree_of_cons J.cons (consistent hs.1 hs.2) J.rank
  intro p i j hi hj hl hn he _ _
  rw [← (ha _ (mem_children hj).2).2,← (ha _ (mem_children hi).2).2]
  exact sibBase_holds n ρ rk J p i j hi hj hl hn he

include good in
theorem matching : Matching := by
  rintro M ⟨hs,hne⟩
  induction hs with
  | sro => contradiction
  | @exp M n hs ih =>
    by_cases h : M = SRO
    · subst M;exact base n
    have ht := ih h
    have hm : standard M := ⟨hs,h⟩
    by_cases he : M = []
    · subst M;exact ht
    by_cases hz : col M (M.length-1) = (0,0,0)
    · rw [expand_zero_last he hz];exact shorten good hm ht _
    clear hne
    induction n with
    | zero =>
      obtain ⟨p,_,hp⟩ := expand_zero_take he
      rw [hp];exact shorten good hm ht _
    | succ n prev =>
      cases n with
      | zero => rw [expand_one];exact shorten good hm ht _
      | succ n => exact step good hm ht hz (by omega) prev

theorem complete_of_regular (hg : Regular) : Complete :=
  Vault.Sweep.complete_of_order (matching hg) hg

theorem complete_of_review (hr : Review) : Complete :=
  complete_of_regular (good_iff.mpr hr)

#print axioms matching
#print axioms complete_of_regular
#print axioms complete_of_review

end Ytosk.Inverse.OrderProof

