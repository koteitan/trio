import Inverse.VaultReturnLayerInner

/-! # Rank descent closes the last comparison on the full domain -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



/-- At a maximal active node the left row wins. This produces a new pivot
at strictly smaller call rank with all three hypotheses of the induction. -/
theorem layered_descent : NestedActive := by
  intro M p H hv ht safe rk n h hh x b y t prev small lower sharp ih start end' low Q e pivot gt i k a L P w last r s rep u cut v gap old lows src m E slot span
  have rank := (last.path.move last.toVisit).rank
  have len : u ≤ t := by omega
  have c : Layered.Core M p n rk x b i k a u m :=
    ⟨span,start.zero,last.heart.bottom,fun nn sm => prev nn (sm.trans_le rank),rank.trans_lt small,lows⟩
  obtain ⟨l,init⟩ := c.begin_path H hv ht h hh
  obtain ⟨z',cur,stop⟩ := last_bounded
    (R:=ActivePath.ZeroNode M rk x b i a u m l) (u:=u) init (fun _ pt => pt.old)
  have win := c.win H hv ht h hh (fun g o n hl lt => lower g o n hl (lt.trans_le rank))
    (fun g hl lt => sharp g hl (lt.trans_le rank)) cur stop
  obtain ⟨D,w',newPivot,big⟩ := cur.toZeroTrack.pivot H hv safe h hh cur.bridge c.frame.size
    prev lower sharp small rank win
  have lt := cur.smaller.trans_le rank
  have sm := lt.trans small
  obtain ⟨i',k',a',L',P',w'',next⟩ := newPivot.chase
  obtain ⟨r',t',replay⟩ := next.inner_replay H.std hv h cur.right.guard.2.1 sm
  have first := (next.inner_long H h hh (fun nn l => prev nn (l.trans lt)) sm replay).2
  have inner := Layered.inner_start H.std hv safe c.frame c.bound cur newPivot first
  have window := c.window H.std hv h start len cur
    (fun _ pos le => (v.maps H.std hv h small start.toInnerStart len last pos le).2) inner
  exact ih _ _ _ _ lt window (c.path_guard H.std hv cur)
    (c.low_bound H hv ht h hh cur stop) _ _ newPivot big

theorem full_correspondence : Forest.Complete :=
  complete_of_layer_active layered_descent


#print axioms layered_descent
#print axioms full_correspondence
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
