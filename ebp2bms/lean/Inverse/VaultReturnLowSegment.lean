import Inverse.VaultReturnLowWitness

/-! # After a low grandchild the common segment has no middle-row shift -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {l : Nat}

theorem unguarded (lt : x < i) (low : entry M 1 i ≤ entry M 1 x)
    (sub : Anc0 M i j) : ¬ TRIO.le1 M x j := by
  intro g
  have path := row_one g
  exact low.not_gt ((le1_window g.2.1 path).mp g i (anc_between path i lt.le sub.le) sub lt.ne')

namespace LowWitness
variable (f : LowWitness M rk x b a u m l)
include f

theorem paths (gap : HeartGap M x a r u) (hl : l ≤ j) (le : j < u) :
    Anc0 M (x+l) (x+j) ∧ Anc0 M (a+l) (a+j) := by
  have path := anc_between f.path (a+j) (by omega) (by omega)
  exact ⟨(gap.same.ancestor le.le hl (gap.same.depth le)).mpr path,path⟩

theorem aligned (gap : HeartGap M x a r u) :
    Aligned M (x+l) (a+l) (u-l) := by
  have := gap.same.depth f.old
  have := f.late
  intro q hq
  have lt : l+q < u := by omega
  have ng := unguarded (by omega : x < x+l) f.low (f.paths gap (by omega) lt).1
  have mid := gap.same.middle lt
  rw [if_neg ng] at mid
  have zero : entry M 2 (a+(l+q)) = entry M 2 (x+(l+q)) := e2_of_col (gap.same _ lt)
  rw [Nat.add_assoc,Nat.add_assoc]
  have := gap.same.depth lt
  exact ⟨by omega,by omega,zero.symm⟩

theorem active (before : x < a) (gap : HeartGap M x a r u) (path : Anc0 M (x+l) (x+u)) :
    ReturnGap M (x+l) (a+l) (u-l) := by
  have := f.late
  have := f.old
  refine ⟨by omega,by omega,by have := gap.size;omega,f.aligned gap,?_⟩
  have ng := unguarded (by omega : x < x+l) f.low path
  have hd := gap.drop
  rw [heartCol,if_neg ng,Nat.add_zero] at hd
  rw [translateCol,show x+l+(u-l) = x+u by omega,show a+l+(u-l) = a+u by omega,
    show entry M 0 (a+l) - entry M 0 (x+l) = entry M 0 a - entry M 0 x by
      rw [gap.same.depth f.old];omega]
  exact hd

theorem synced {V U : T} (gap : HeartGap M x a r u) (len : x+u < b) (bl : b < M.length)
    (maps : ∀ t, 1 < t → t ≤ u → BranchStep M x a t V U) :
    Synced M (x+l) (a+l) (u-l) := by
  intro t ht j hj
  have := f.old
  have := f.late
  obtain ⟨_,q,eq,map⟩ := maps (l+t) (by omega) (by omega)
  have sub := (f.paths gap (by omega : l ≤ l+j) (by omega)).1
  have low : entry (M.take (x+(l+t))) 1 (x+l) ≤ entry (M.take (x+(l+t))) 1 x := by
    rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];exact f.low
  have ng := unguarded (by omega : x < x+l) low (anc0_to_take sub (by omega : x+(l+j) < x+(l+t)))
  have e := map.low _ (by omega) (by rw [List.length_take];omega) ng
  rw [show x+(l+j)+q = a+(l+j) by omega] at e
  simp only [Nat.add_assoc]
  exact ⟨e.1.symm,e.2.symm⟩

end LowWitness


#print axioms LowWitness.active
#print axioms LowWitness.synced
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
