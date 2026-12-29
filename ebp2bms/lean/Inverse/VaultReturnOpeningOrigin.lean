import Inverse.VaultReturnOpeningMiddle

/-! # Locate the first return that lowers the differing column -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



open Classical

theorem Fit.next_col (f : Fit M x i r t) (le : u ≤ t) (hl : i+u < M.length) :
    entry M 0 (i+u) ≤ entry M 0 (x+u) + (entry M 0 i - entry M 0 x) ∧
    (entry M 0 (i+u) = entry M 0 (x+u) + (entry M 0 i - entry M 0 x) →
      entry M 1 (i+u) ≤ entry M 1 (x+u) + (if TRIO.le1 M x (x+u) then r else 0)) := by
  rcases le.lt_or_eq with lt|rfl
  · exact ⟨(f.same.depth lt).le,fun _ => (f.same.middle lt).le⟩
  have hd := (f.stop.resolve_left hl.ne).drop
  rw [entry_col M (i+u)] at hd
  simp only [heartCol,TRIO.collt] at hd
  omega

theorem Fit.dropped (f : Fit M x i r u) (hl : i+u < M.length)
    (dep : entry M 0 (i+u) = entry M 0 i + 2)
    (left : entry M 0 (x+u) = entry M 0 x + 2)
    (mid : entry M 1 (x+u) = entry M 1 x + 1) (zero : entry M 2 (x+u) = 0) :
    entry M 1 (i+u) ≤ entry M 1 i := by
  have hd := (f.stop.resolve_left hl.ne).drop
  have := f.depth
  have := f.before
  have := f.same.base f.pos (by omega)
  rw [entry_col M (i+u)] at hd
  simp only [heartCol,TRIO.collt] at hd
  split at hd <;> omega

variable {B L : List T}

def Origin (M : Mat) (rk : Bool → Nat → Nat) (x y u : Nat) (B : List T)
    (a : Nat) (L : List T) :=
  ∃ i k b q D P w r v,
    Chase M rk y B i D ∧ Visit M rk i k b q D P w ∧ Chase M rk b (P ++ [w]) a L ∧
    Replay M x y i r v ∧ u < v ∧ entry M 1 (a+u) ≤ entry M 1 b

theorem Chase.origin (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (g : Chain M d j t) (rise : RaisedAt M d j t s c)
    (small : rk true (j+s) < rk true n) (ch : Chase M rk (j+s) B a L)
    (left : entry M 0 (d+s+u) = entry M 0 (d+s) + 2)
    (mid : entry M 1 (d+s+u) = entry M 1 (d+s) + 1) (zero : entry M 2 (d+s+u) = 0)
    (fit : Fit M (d+s) a r u) (hl : a+u < M.length)
    (dep : entry M 0 (a+u) = entry M 0 a + 2) (high : entry M 1 (d+s) < entry M 1 (a+u)) :
    Origin M rk (d+s) (j+s) u B a L := by
  have := rise.late
  have := g.before
  have := g.size
  induction ch generalizing r with
  | start =>
    have := fit.dropped hl dep left mid zero
    have := (g.same s (by omega)).2.1
    omega
  | @move i k a q D P w path step ih =>
    obtain ⟨r',v,f,_⟩ := path.replay hs hv h g rise small
    obtain ⟨b,next⟩ := step.next.fit hs
    have := (f.toFit.join next).maximal fit.same hl.le
    rcases lt_or_eq_of_le (by omega : u ≤ v) with lt|eq
    · exact ⟨i,k,a,q,D,P,w,r',v,path,step,.start,f,lt,fit.dropped hl dep left mid zero⟩
    subst v
    have := next.before
    have := next.depth
    have := f.depth
    have hi : i+u < M.length := by omega
    obtain ⟨le,cmp⟩ := next.next_col (by omega : u ≤ b) hl
    have := (f.toFit.next_col le_rfl hi).1
    have eq : entry M 0 (i+u) = entry M 0 i + 2 := by omega
    have low := f.toFit.dropped hi eq left mid zero
    have ng : ¬ TRIO.le1 M i (i+u) := by
      intro gd
      have := f.pos
      exact low.not_gt ((le1_window hi (row_one gd)).mp gd _ (row_one gd) (.refl _) (by omega))
    have bound := cmp (by omega)
    rw [if_neg ng] at bound
    obtain ⟨i',k',b',q',D',P',w',r'',v',earlier,change,tail,replay,long,ceiling⟩ :=
      ih f.toFit hi eq (by omega)
    exact ⟨i',k',b',q',D',P',w',r'',v',earlier,change,tail.move step,replay,long,by omega⟩


#print axioms Chase.origin
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
