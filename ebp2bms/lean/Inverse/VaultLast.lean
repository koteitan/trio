import Inverse.VaultTagFrame

/-! # Local correctness through a final 200 at height zero -/
namespace Ytosk.Inverse.Vault
namespace Tags
open T Forest Groups Layers
open Principal (standard)
open Woods (list mem sorted)
variable {M P N Q : Mat} {p i n j : Nat} {L K : Segment} {X Y : List Segment} {ρ : Valn}

open BMRank (rank Correct)
variable {D : trio.State}

theorem value_at (h : Placed 0 L) (hs : standard (lastM L)) :
    evaluate (lastM L) = value L := by
  have hc := consistent hs.1 hs.2
  have ch : Child [(2,0,0)] 0 := ⟨by decide,rfl,by intro i hi hi';simp at hi';omega⟩
  have f : Frame L (lastM L) (valuation (lastM L)) 0 := frame h ch hc
  have hl : endAt L + 1 = (lastM L).length := by
    rw [lastM,List.length_append];rfl
  apply f.eval (x:=one) h hs hc _ (valid h)
  rw [(hc _ f.size).1,oRhs,(hc _ f.size).2,vRhs,e1_of_col f.extra,if_pos rfl,children_last_nil hl]
  rfl

theorem exact (h : Placed 0 L) (hs : standard (lastM L)) (i n : Nat) :
    evaluate (expand (lastM L) i) = fs (evaluate (lastM L)) (natT n) ↔ i = n := by
  rw [value_at h hs,step_eval h hs]
  exact (Nested.increasing (sequence L 0).1).injective.eq_iff

theorem bounds (h : Placed 0 L) (hs : standard (lastM L)) : Remaining.At (lastM L) := by
  rw [Remaining.At,value_at h hs]
  refine ⟨valid h,fun n => ⟨n+2,le_rfl,?_⟩⟩
  rw [step_eval h hs]
  exact ⟨(Nested.increasing (sequence L 0).1 (by omega : n < n+2)).le,
    (Normal.omega_ot (valid h) (sequence L 0).1 _).2⟩

#print axioms value_at
#print axioms exact
#print axioms bounds
end Tags
end Ytosk.Inverse.Vault
