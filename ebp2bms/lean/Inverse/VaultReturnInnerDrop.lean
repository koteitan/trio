import Inverse.VaultReturnInnerGuardedEnd

/-! # The first differing leaf must lie strictly before the outer cut -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}


theorem OpeningPair.inner_drop (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (end' : GuardedEnd M x b y t)
    (last : LastRise M rk y B i k a L P w) (rep : InnerReplay M y i a r s)
    (cut : u = min t s) (long : 1 < u)
    (gap : LayerGap M x a u) (same : kids M a = kids (M.take (a+u)) a ++ R)
    (f : OpeningPair M x a b u m) :
    u < t ∧ u = s ∧ Opened M y (y+m) (y+u) ∧
    entry M 1 (y+u) = entry M 1 y + 1 ∧ entry M 1 y < entry M 1 (a+u) ∧
    entry M 0 (a+u) = entry M 0 a + 2 := by
  have := start.len
  have := start.size
  have := start.rightLen
  have := gap.room
  have all := last.path.move last.toVisit
  have prior : Before M p rk (rk true a) := fun nn lt => prev nn (lt.trans_le all.rank)
  have hr := all.rank.trans_lt small
  obtain ⟨ch,_,_,dep⟩ := f.layer_drop H.std gap
  have oppose (c) (gd : TRIO.le1 M c y) (mid : entry M 1 (a+u) ≤ entry M 1 c)
      (lo : (valuation M).v c < (valuation (M.take b)).v (x+u)) : False := by
    obtain ⟨e,g,em,ev⟩ := all.guard_from gd
    exact lo.not_ge ((f.layer_bound H hv h hh prior hr gap (by omega) start.size same g
      (mid.trans_eq em.symm)).trans_eq ev)
  have lt : u < t := by
    by_contra! le
    obtain ⟨c,gd,mid,lo⟩ := end'.low H.std start rep.final.toFit cut f.left gap.room dep (by omega)
    exact oppose c gd mid lo
  have ys : u = s := by omega
  have op := start.open_copy long lt f.left
  obtain ⟨leaf,zero,le⟩ := op.leaf H.std (by omega)
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have := X.r0p _ _ (mem_children_iff.mp ch).2
  have := X.r0p _ _ (mem_children_iff.mp f.child).2
  have := X.r0p _ _ (mem_children_iff.mp leaf).2
  have := X.r0p _ _ (mem_children_iff.mp op.child).2
  have := op.high
  have := rep.final.depth
  have inc : entry M 1 (y+u) ≤ entry M 1 (a+u) := by
    by_contra! bad
    obtain ⟨c,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (y+u))
    have := T0H10Core.par1_row_eq_succ X.r1s hp
    have gd := guard_below op.child (guard_below leaf
      (le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans (mem_children leaf).2)) hp
        (mem_children leaf).2) (par_lt _ _ _ _ hp).ne)
      (by rintro rfl;exact par1_e2_ne_one X.loc.2.1 hp op.bot)
    exact oppose c gd (by omega) ((strict_ancestor H.std hv (by omega : y+u < y+t)
      start.rightLen hp).trans_le (start.leaf_le H.std lt f.left))
  have g : HeartGap M y a (r+1) u := by
    rw [ys]
    exact rep.final.stop.resolve_left (by omega)
  have hd := g.drop
  rw [entry_col M (a+u)] at hd
  simp only [heartCol,TRIO.collt] at hd
  have gd : TRIO.le1 M y (y+u) := by
    by_contra ng
    rw [if_neg ng] at hd
    omega
  have := (le1_window gd.2.1 (row_one gd)).mp gd _ (row_one gd) (.refl _) (by omega)
  exact ⟨lt,ys,op,by omega,by omega,by omega⟩



def InnerOrigin (M : Mat) (rk : Bool → Nat → Nat) (y u : Nat) (B : List T) (a : Nat) (L : List T) :=
  ∃ i k b q D P w,
    Chase M rk y B i D ∧ Visit M rk i k b q D P w ∧ Chase M rk b (P ++ [w]) a L ∧
    (y = i ∨ ∃ r v, Replay M y y i r v ∧ u < v) ∧ entry M 1 (a+u) ≤ entry M 1 b

theorem Chase.inner_origin {z : Nat} (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hy : y < M.length) (small : rk true y < rk true n)
    (ch : Chase M rk y B a L)
    (left : entry M 0 (y+u) = entry M 0 y + z)
    (mid : entry M 1 (y+u) = entry M 1 y + 1) (zero : entry M 2 (y+u) = 0)
    (fit : Fit M y a r u) (hl : a+u < M.length)
    (dep : entry M 0 (a+u) = entry M 0 a + z) (high : entry M 1 y < entry M 1 (a+u)) :
    InnerOrigin M rk y u B a L := by
  induction ch generalizing r with
  | start => exact False.elim (lt_irrefl _ fit.before)
  | @move i k a q D P w path step ih =>
    rcases path.replay_root hs hv h hy small with eq|⟨r',v,f⟩
    · exact ⟨i,k,a,q,D,P,w,path,step,.start,.inl eq,fit.drop_at_depth hl dep left mid zero⟩
    obtain ⟨b,next⟩ := step.next.fit hs
    have := (f.toFit.join next).maximal fit.same hl.le
    rcases lt_or_eq_of_le (by omega : u ≤ v) with lt|eq
    · exact ⟨i,k,a,q,D,P,w,path,step,.start,.inr ⟨r',v,f,lt⟩,fit.drop_at_depth hl dep left mid zero⟩
    subst v
    have := next.before
    have := next.depth
    have := f.depth
    have hi : i+u < M.length := by omega
    obtain ⟨le,cmp⟩ := next.next_col (by omega : u ≤ b) hl
    have := (f.toFit.next_col le_rfl hi).1
    have eq : entry M 0 (i+u) = entry M 0 i + z := by omega
    have low := f.toFit.drop_at_depth hi eq left mid zero
    have ng : ¬ TRIO.le1 M i (i+u) := by
      intro gd
      have := f.pos
      exact low.not_gt ((le1_window hi (row_one gd)).mp gd _ (row_one gd) (.refl _) (by omega))
    have bound := cmp (by omega)
    rw [if_neg ng] at bound
    obtain ⟨i',k',b',q',D',P',w',earlier,change,tail,replay,ceiling⟩ :=
      ih f.toFit hi eq (by omega)
    exact ⟨i',k',b',q',D',P',w',earlier,change,tail.move step,replay,by omega⟩





#print axioms Chase.inner_origin
#print axioms OpeningPair.inner_drop
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
