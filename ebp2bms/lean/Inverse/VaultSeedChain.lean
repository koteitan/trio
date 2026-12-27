import Inverse.VaultSeedSibling

/-! # A sequence of sibling upgrades gives a nested route of arbitrary depth -/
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

inductive Chain (M : Mat) (r q : Nat) : Nat → Prop
  | last {d : Nat} : Link M r d q → Chain M r q d
  | cons {d j : Nat} : Link M r d j → Chain M r q j → Chain M r q d

theorem Chain.first (h : Chain M r q d) : ∃ j, Link M r d j := by
  cases h with
  | last h => exact ⟨_,h⟩
  | cons h _ => exact ⟨_,h⟩

theorem Chain.tables (h : Chain M r q d)
    (hm : standard M) (hn : standard N)
    (hg : Good3 M (valuation M)) (gg : Good3 N (valuation N))
    (he : N.take p = M.take p) (hq : q < p)
    {V G : T} (hmq : (valuation M).v q = target V G)
    (hnq : (valuation N).v q = level V G) (hl : V < level V G) (hu : level V G < target V G) :
    d < q ∧ Route V G ((valuation M).v d) ((valuation N).v d) ∧ V < lev ((valuation N).v d) ∧
      topped M d = true ∧ topped N d = true := by
  have X := (sInvXJ_std hm.1 hm.2).1
  have Y := (sInvXJ_std hn.1 hn.2).1
  induction h with
  | @last d hd =>
    have hh := hd.copy X he hq
    refine ⟨(hd.forward X).1,?_,?_,(hd.forward X).2.1,(hh.forward Y).2.1⟩
    · rw [hd.value hm hg,hh.value hn gg,hmq,hnq]
      exact .leaf (by rw [← hnq];exact gg.ot_v _ (mem_children hh.after).2) hl hu
    rw [hh.value hn gg,lev_psi,hnq];exact hl
  | @cons d j hd _ ih =>
    have hh := hd.copy X he (ih.1.trans hq)
    have hj := gg.ot_v _ (mem_children hh.after).2
    refine ⟨(hd.forward X).1.trans ih.1,?_,?_,(hd.forward X).2.1,(hh.forward Y).2.1⟩
    · rw [hd.value hm hg,hh.value hn gg]
      exact .index hj ih.2.2.1 ih.2.1
    rw [hh.value hn gg,lev_psi]
    apply ih.2.2.1.trans
    apply lev_lt_of_ne_z
    intro hh'
    have := ih.2.2.1
    rw [hh'] at this;exact T.not_lt_z _ this

#print axioms Chain.tables

end Indirect
end Ytosk.Inverse.ThirdRow

