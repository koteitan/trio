import Inverse.VaultReturnStableActive

/-! # The same unshifted comparison occurs below a bump and below a counted child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {l : Nat}
structure LowSpan (M : Mat) (rk : Bool → Nat → Nat) (x b a u l : Nat) : Prop where
  late : 0 < l
  old : l < u
  path : Anc0 M (a+l) (a+u-1)
  low : entry M 1 (x+l) ≤ entry M 1 x
  zero : entry M 2 (a+l) = 0
  smaller : rk true (a+l) < rk true a
  change : Anc0 M (x+l) (x+u) ∨ (valuation (M.take (a+u))).o (a+l) < (valuation M).o (a+l)
  rev : (valuation (M.take b)).o (x+l) ≤ (valuation M).o (a+l)

theorem LowCut.span (f : LowCut M p n rk x b a r u m l) : LowSpan M rk x b a u l :=
  ⟨Nat.zero_lt_of_lt f.witness.late,f.witness.old,f.witness.path,f.witness.low,f.witness.zero,
    f.witness.sub.trans f.frame.small,.inr f.witness.gain,f.witness.rev⟩

variable {D F : List Nat} {E : T}
theorem StableTail.span (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (y : StableTail M x b a u m l D F)
    (slot : OldSlot M x b i k a u m E) (low : entry M 1 (x+l) ≤ entry M 1 x)
    (alt : Anc0 M (x+l) (x+u) ∨
      (valuation (M.take (a+u))).o (a+l) < (valuation M).o (a+l)) :
    LowSpan M rk x b a u l := by
  have := f.inside
  obtain ⟨A,_,er,_,ef⟩ := y.old
  have top' := (f.target.high _ (cl_mem_children f.right) (by omega)).2
  obtain ⟨rc',rl,zr⟩ := old_zero H.std top' (show a+l ∈ CL (M.take (a+u)) (a+m) by simp [er])
  have := (mem_children rc').1
  have mem : a+l ∈ CL M (a+m) := by simp [ef]
  exact ⟨by omega,by omega,y.low_path H.std hv f slot low alt,low,zr,
    (rank_at_child h mem).trans (rank_at_child h f.right),alt,y.high⟩

namespace LowSpan
variable (f : LowSpan M rk x b a u l)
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

end LowSpan





#print axioms LowCut.span
#print axioms StableTail.span
#print axioms LowSpan.synced
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
