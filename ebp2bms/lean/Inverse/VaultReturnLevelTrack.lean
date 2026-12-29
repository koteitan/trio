import Inverse.VaultReturnLevelGuard

/-! # Follow the last old child through any number of level edges -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}

def SuffixPath (M : Mat) (a u m l : Nat) :=
  ∀ j, a+l ≤ j → j < a+u → Anc0 M (a+m) j → Anc0 M (a+l) j

structure LevelTrack (M : Mat) (rk : Bool → Nat → Nat) (x b a u m l : Nat) : Prop
    extends LevelPoint M rk x a u m l where
  zero : entry M 2 (x+l) = 0
  bot : entry M 2 (a+l) = 0
  suffixPath : SuffixPath M a u m l
  low : (valuation (M.take (a+u))).o (a+l) ≤ (valuation (M.take b)).o (x+l)
  high : (valuation (M.take b)).o (x+l) ≤ (valuation M).o (a+l)
  change : Anc0 M (x+l) (x+u) ∨ (valuation (M.take (a+u))).o (a+l) < (valuation M).o (a+l)

theorem CountedSpan.track (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (cnt : CountedSpan M x b i k a r u m l D F) (high : entry M 1 (x+l) = entry M 1 x+1) :
    LevelTrack M rk x b a u m l := by
  have f := cnt.frame
  obtain ⟨lc,rc,old,mem⟩ := cnt.tail.grands H.std f high
  have := f.gap.size
  refine ⟨⟨anc0_of_child lc.leaf,lc.par,old,(rank_at_child h mem).trans
    (rank_at_child h f.right)⟩,lc.zero,rc.zero,?_,cnt.tail.low,cnt.tail.high,cnt.change⟩
  intro j lt le path
  rcases cnt.change with active|inc
  · have eq : j = a+(j-a) := by omega
    rw [eq]
    exact (f.gap.same.ancestor (by omega) (by omega : l ≤ j-a) (f.gap.same.depth (by omega))).mp
      (anc_between active _ (by omega) (by omega))
  obtain ⟨_,_,er,_⟩ := cnt.tail.old
  have rc' : a+l ∈ CL (M.take (a+u)) (a+m) := by simp [er]
  have := f.inside
  obtain ⟨B,eb⟩ := grew_last H.std hv f.gap.size.le
    (by rw [entry_take M 2 (by omega),rc.top];decide) (cl_mem_children rc') (.refl _) (by omega) inc
  exact anc0_of_take (anc0_last_child (by simp [eb]) (anc0_to_take path le) lt
    (by rw [List.length_take];omega))

theorem LevelTail.suffixPath (hs : standard M) (f : LevelFrame M x b a r u z')
    (y : LevelTail M x b a u z' l D F) (start : SuffixPath M a u m z') :
    SuffixPath M a u m l := by
  obtain ⟨A,_,er,_⟩ := y.old
  have := f.gap.size
  have := (mem_children (cl_mem_children
    (show a+l ∈ CL (M.take (a+u)) (a+z') by simp [er]))).1
  intro j lt le path
  exact anc0_of_take (anc0_last_child (f.right.last_child hs er)
    (anc0_to_take (start _ (by omega) le path) le) lt (by rw [List.length_take];omega))

theorem LevelTail.advance (H : Data M p) (h : Ready M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (slot : OldSlot M x b i k a u m E)
    (pt : LevelTrack M rk x b a u m z')
    (lf : LevelFrame M x b a r u z') (y : LevelTail M x b a u z' l D F)
    (change : Anc0 M (x+l) (x+u) ∨ (valuation (M.take (a+u))).o (a+l) < (valuation M).o (a+l)) :
    LowSpan M rk x b a u l ∨
    (z' < l ∧ LevelTrack M rk x b a u m l ∧ Level M (x+l) ∧ Level M (a+l)) := by
  have := f.len
  have := f.size
  have al := f.gap.size
  obtain ⟨A,ea,er,_,ef⟩ := y.old
  obtain ⟨lc,ll,lz⟩ := lf.left.old H.std (show x+l ∈ CL (M.take (x+u)) (x+z') by simp [ea])
  obtain ⟨rc,rl,rz⟩ := lf.right.old H.std (show a+l ∈ CL (M.take (a+u)) (a+z') by simp [er])
  have := (mem_children lc).1
  have mem : a+l ∈ CL M (a+z') := by simp [ef]
  have sm := (rank_at_child h mem).trans pt.smaller
  have suf := y.suffixPath H.std lf pt.suffixPath
  have path := pt.path.trans (anc0_of_child lc)
  have := path.le
  have right := (f.gap.same.ancestor (by omega) (by omega : m ≤ l)
    (f.gap.same.depth (by omega))).mp path
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have := T0H10Core.par1_row_eq_succ X.r1s pt.parent
  have := f.gap.same.base f.gap.pos (by omega)
  have := lf.left.2 _ lc
  by_cases lo : entry M 1 (x+l) ≤ entry M 1 x
  · left
    refine ⟨by omega,by omega,suf _ (by omega) (by omega) ?_,lo,rz,sm,change,y.high⟩
    have mid := f.gap.same.middle (by omega : l < u)
    apply last_path H.std al f.target (cl_mem_children f.right) rl right
      (by split at mid <;> omega) suf
    obtain ⟨R,e⟩ := slot.right
    have ord := cl_sorted (M.take (a+u)) a
    rw [e] at ord ⊢
    intro j hj
    rcases List.mem_append.mp hj with hm|hm
    · exact ((List.pairwise_append.mp ord).2.2 _ hm _ List.mem_cons_self).le
    rw [List.mem_singleton.mp hm]
  have hp := par1_same_of_eq (mem_children lc).2 (mem_children_iff.mp lc).2 (by omega) pt.parent
  have next : LevelPoint M rk x a u m l := ⟨path,hp,by omega,sm⟩
  have := T0H10Core.par1_row_eq_succ X.r1s (pt.toLevelPoint.parent_right H.std f)
  have := T0H10Core.par1_row_eq_succ X.r1s (next.parent_right H.std f)
  exact .inr ⟨by omega,⟨next,lz,rz,suf,y.low,y.high,change⟩,
    lf.left.descend H.std lc (by omega),lf.right.descend H.std rc (by omega)⟩


#print axioms CountedSpan.track
#print axioms LevelTail.advance
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
