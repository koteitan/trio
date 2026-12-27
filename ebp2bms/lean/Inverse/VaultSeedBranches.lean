import Inverse.VaultSeedCommon

/-! # Earlier grandchildren and their bump sums are unchanged -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Indirect
open Extension Extension.Walk V3Main.SeedPF ACpF

variable (H : Fork M P p r q)
include H

theorem Fork.past (hi : i < q) (hj : j ∈ children M i) (he : e ∈ children M i)
    (hj' : j < q) (hl : e < j) (hi' : entry M 2 i ≠ 0)
    (ha : Anc0 M e k) (hk : k < q) :
    (valuation P).o k = (valuation M).o k := by
  have hq := par_lt _ _ _ _ H.parL
  have hi'':= hi.trans hq
  have hkp := hk.trans hq
  have ht : Anc0 P e k := by
    have hx : Anc0 (M.take p) e k := by
      induction ha with
      | refl => exact .refl _
      | step hp _ ih =>
        have hm := par_lt _ _ _ _ hp
        exact .step ((par_take M 0 _ hkp).trans hp) (ih (hm.trans hk) (hm.trans hkp))
    rw [← H.common] at hx
    exact anc0_of_take hx
  have hjP := (H.childList hi).symm ▸ hj
  have heP := (H.childList hi).symm ▸ he
  rw [earlier_out H.left hj he (hj'.trans hq) hl hi' ha hkp,
    earlier_out H.right hjP heP (hj'.trans hq) hl (by rwa [H.row hi'']) ht hkp,H.common]

theorem Fork.sameBump (hi : i < q) (he : e < q) :
    col P e = bump P i ↔ col M e = bump M i := by
  have hq := par_lt _ _ _ _ H.parL
  rw [← col_take P (he.trans hq),← bump_take P (hi.trans hq),H.common,
    col_take _ (he.trans hq),bump_take _ (hi.trans hq)]

#print axioms Fork.past
end Indirect
end Ytosk.Inverse.ThirdRow

