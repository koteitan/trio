import Inverse.VaultOrderSide

/-! # A bump before the cut reads only old grandchildren -/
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

open ThirdRow AT0
namespace Scene
variable (H : Scene M N r L q n)
include H

theorem bumpChild (hi : i < r+L) (hq : i ≠ q) (hj : j ∈ children N i) : j < r+L := by
  rw [H.kids hi] at hj
  have ⟨hl,hp⟩ := mem_children_iff.mp hj
  have := H.source.len
  by_contra! hh
  rw [show j=r+L by omega,H.parent] at hp
  exact hq (Option.some.inj hp).symm

theorem weights (hi : i < r+L) (hq : i ≠ q) : bumpW N τ i = bumpW (M.take (r+L)) τ i := by
  rw [← H.common,bumpW,bumpW,children_take,List.filter_eq_self.mpr
    (fun _ hj => decide_eq_true (H.bumpChild hi hq hj))]
  congr 3
  apply List.map_congr_left
  intro j hj
  rw [bumpTerm,bumpTerm,col_take _ (H.bumpChild hi hq hj),bump_take _ hi]
  split
  next hb =>
    have hs (e) (he : e ∈ children N j) : e < r+L := by
      have h := H.source
      obtain ⟨_,_,_,_,ha,hb'⟩ := h.delta
      rw [H.dest,h.step ha hb'] at hj hb he
      exact (bmp_N2g h.len h.pos h.anc H.parent ha H.reps h.heights.1 H.noBump hi hj hb).2 e he
    rw [children_take,List.filter_eq_self.mpr (fun e he => decide_eq_true (hs e he))]
  rfl

theorem away (hb : col M j = bump M i) (he : e ∈ children M j)
    (hn : q ≠ r) : e ≠ q := by
  rintro rfl
  have hp := (mem_children_iff.mp he).2
  rw [(H.source.indirect H.parent hn).1] at hp
  have hh := e2_of_col (show col M j = (entry M 0 i+1,entry M 1 i,1) from hb)
  rw [← Option.some.inj hp,H.source.heights.1] at hh
  contradiction

#print axioms weights
end Scene

end Ytosk.Inverse.OrderProof

