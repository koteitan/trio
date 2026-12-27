import Inverse.VaultSeedBumpIndex

/-! # A resolved counted path gives a pair of principal outputs -/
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

variable {G : T} (H : Context M P p r q d G rk)
include H


def Answer (M P : Mat) (r d i : Nat) (G : T) :=
  (CL M i = [] → TipRoute M P r i G) ∧ (CL M i ≠ [] → Resolved M P r d i G)

omit H in
theorem tip_positive {V G : T} (h : Route V G (psi s z z) (psi t z z)) : V < t := by
  cases h with
  | leaf _ ht _ => exact ht
  | index _ ht _ =>
    exact ht.trans (lev_lt_of_ne_z (by intro he;subst t;exact T.not_lt_z _ ht))
  | arg ht _ _ => exact ht
  | sum _ h => exact (h.shape.1 rfl).elim

theorem Context.pairOut (hi : Line M r q d i) (hl : rk true i < rk true r)
    (ha : Answer M P r d i G) :
    PairOT ((valuation M).v r) G ((valuation M).o i) ((valuation P).o i) := by
  have hm := hi.branch.guard.2.2.1
  have hp : i < P.length := by have := H.right.len;have := hi.seen.1.2.1;have := par_lt _ _ _ _ H.parR;omega
  refine ⟨H.leftGood.ot_o i hm,H.rightGood.ot_o i hp,(H.fixed _ hi.seen).1,?_⟩
  have he : (valuation M).o i = psi ((valuation M).v i) (input M i) z :=
    o_cl_eq H.ready.cons H.leftGood hm
  have he' : (valuation P).o i = psi ((valuation P).v i) (input P i) z :=
    o_cl_eq (consistent H.right.std.1 H.right.std.2) H.rightGood hp
  rw [he,he']
  refine ⟨_,_,_,_,rfl,rfl,?_⟩
  by_cases hn : CL M i = []
  · have hn' := (H.list hi.seen.1.2.1 hi.seen.1.1.ne').trans hn
    rw [show input M i = z by rw [input,hn];rfl,show input P i = z by rw [input,hn'];rfl]
    exact ⟨tip_positive (ha.1 hn),.inl ⟨rfl,rfl,ha.1 hn⟩⟩
  obtain ⟨hle,hv⟩ := H.index hi hl hn
  rw [hv]
  exact ⟨H.vis hi hl,.inr ⟨rfl,(H.fixed _ hi.seen).2 (H.vis hi hl),_,hle,ha.2 hn⟩⟩

#print axioms Context.pairOut

end Indirect
end Ytosk.Inverse.ThirdRow

