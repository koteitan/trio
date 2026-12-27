import Ytosk.V3T2SrcQuiet
import Inverse.VaultSeedPowerSum

/-! # Both evaluations agree on parents and earlier branches -/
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

theorem earlier_out (H : Data M p) (hj : j ∈ children M i)
    (he : e ∈ children M i) (hj' : j < p) (hl : e < j) (hi : entry M 2 i ≠ 0)
    (ha : Anc0 M e k) (hk : k < p) :
    (valuation M).o k = (valuation (M.take p)).o k := by
  have I := H.inv
  have ht : j ∈ children (M.take p) i := by rw [children_take];simp [hj,hj']
  exact (H.agree hk).1 fun h =>
    chg_only_last H.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hi he ht hl h ha

theorem parent_out (H : Data M p) (hi : i < p) (hp : par M 1 i = some m) :
    (valuation M).v m = (valuation (M.take p)).v m := by
  have I := H.inv
  have hm := (par_lt _ _ _ _ hp).trans hi
  exact (H.agree hm).2 fun h =>
    ((chg_struct H.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h).1 rfl hm).2.2 i hi hp

variable (H : Fork M P p r q)
include H

theorem Fork.row (hi : i < p) (n) : entry P n i = entry M n i := by
  rw [← entry_take P n hi,H.common,entry_take M n hi]

theorem Fork.parent (hi : i < p) (n) : par P n i = par M n i := by
  rw [← par_take P n i hi,H.common,par_take M n i hi]

theorem Fork.childList (hi : i < q) : children P i = children M i := by
  have hl : children (M.take p) i = children M i := by
    rw [children_take,children_filter_x H.left.len]
    intro he
    exact hi.ne (Option.some.inj ((mem_children_iff.mp he).2.symm.trans H.parL))
  have hr : children (P.take p) i = children P i := by
    rw [children_take,children_filter_x H.right.len]
    intro he
    exact hi.ne (Option.some.inj ((mem_children_iff.mp he).2.symm.trans H.parR))
  rw [← hr,H.common,hl]

theorem Fork.same_parent (hi : i < p) (hp : par M 1 i = some m) :
    (valuation P).v m = (valuation M).v m := by
  rw [parent_out H.left hi hp,parent_out H.right hi ((H.parent hi _).trans hp),H.common]

#print axioms Fork.same_parent
end Indirect
end Ytosk.Inverse.ThirdRow

