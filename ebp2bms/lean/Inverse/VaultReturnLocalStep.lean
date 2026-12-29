import Inverse.VaultReturnThinOrder

/-! # Local form of the reduction, retaining the matrix for length induction -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



def RisingStep (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat) :=
  ∀ d j t s, Broad.Stage M p n rk d j t s true → Broad.Sharp M rk (rk true (j+s)) →
  ∀ c, RaisedAt M d j t s c → entry M 2 c = 1 →
    (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s) →
  ∀ i k a L P w, LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w →
  ∀ r u, FinalReplay M (d+s) (j+s) (d+t+1) i a r u P →
    HeartGap M (d+s) a (r+1) u →
  ∀ m E, OldSlot M (d+s) (d+t+1) i k a u m E →
  ∀ l D F, CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F →
    entry M 1 (d+s+l) = entry M 1 (d+s)+1 →
    GrandInner M (d+s) (d+t+1) a u m l → l+1 < u →
    entry M 1 (d+s+l) < entry M 1 (d+s+l+1) → False




set_option maxHeartbeats 1500000 in
theorem RisingStep.step (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (solve : RisingStep M p n rk) : Broad.OutputStep M p n rk := by
  intro d j t s ctx sharp
  by_contra fail
  have bad := ctx.failure H hv h hh fail
  obtain ⟨bot,c,hc,path,mid⟩ := Broad.OutputFailure.first H hv h hh ctx sharp bad
  obtain ⟨late,high⟩ := Broad.OutputFailure.late H hv h hh ctx sharp bad
  have rise : RaisedAt M d j t s c := ⟨late,high,bot,hc,path,mid⟩
  have hz := Broad.OutputFailure.one H hv h hh ctx sharp bad rise
  have := ctx.window.before
  have := ctx.window.size
  have := ctx.within
  have hl : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have hr : j+s < M.length := by omega
  have hs := Sibling.take (i:=d+t+1) H.std
  have cons := consistent hs.1 hs.2
  have good := (hv _ (by omega : d+t+1 < M.length)).1.1
  have row : Row (kids (M.take (d+t+1)) (d+s)) := cl_vals cons good hl
  have tall := Broad.RaisedAt.all_tall ctx.window hv rise hz
  rw [← bad.equal] at tall
  have hit : spArg ((valuation M).v (j+s)) z (sumN (kids (M.take (d+t+1)) (d+s))) ≤
      argAt M (j+s) := by
    by_contra! lt
    rw [bad.equal] at lt
    have strict : (valuation M).o (j+s) < (valuation (M.take (d+t+1))).o (d+s) := by
      rw [(output h hh hr ctx.small).1,o_cl_eq cons good hl]
      exact psi_lt_psi_z_iff.mpr (.inr ⟨bad.equal,lt⟩)
    exact bad.failure ⟨strict.le,fun _ _ => strict⟩
  obtain ⟨i,k,a,L,P,w,last⟩ := Broad.Chase.last_rise H hv h hh ctx.prior ctx.lower sharp ctx.small hr
    rise.bottom row tall (Broad.OutputFailure.outrun H hv h hh ctx sharp bad rise hz) hit
  have eq := bad.equal
  obtain ⟨r,u,v⟩ := Broad.LastRise.replay H hv ht h hh ctx rise hz eq last
  have ge := (last.path.absorbs H h hh ctx.prior ctx.small rise.bottom).2.1
  have old : OldTerm M (d+s) a r u P w := by
    rcases last.cases_at H hv h hh hr ctx.small ctx.prior v ge with before|after
    · have middle := Broad.BeforeCut.middle H hv ht h hh ctx rise eq last v hz before
      obtain ⟨m,f⟩ := Broad.MiddleCut.align H hv h hh ctx rise eq last v middle
      exact (Broad.MiddleSlot.impossible H hv ht h hh ctx rise eq last v hz f).elim
    rcases after.gain with ⟨A,b,he,inc,_⟩|⟨b,R,slot,same,big,_⟩
    · have len := congrArg List.length (v.finish.rows u v.finish.pos le_rfl)
      rw [Divergence.kids,he,List.length_map,List.length_map,List.length_append,List.length_singleton] at len
      have := v.bound
      obtain ⟨S,full,stable,_⟩ := extend H.std hv after.gap.size.le he
      have win := after.win
      have miss := last.lost
      rw [Divergence.kids,he,List.map_append,List.map_singleton,← stable] at win
      rw [Divergence.kids,full,List.map_append,List.map_cons] at miss
      obtain ⟨z',R,er,below,above⟩ := win.old_term miss (by simp;omega)
      exact ⟨after.gap,after.win,A,b,z',R,he,by omega,er,below,above,inc,(last.tall z' (by rw [er];simp)).2⟩
    exact (Broad.FinalReplay.no_new H hv ht h hh ctx rise eq last v hz after.gap after.win slot same big).elim
  obtain ⟨m,E,slot⟩ := Broad.OldTerm.align H hv h hh ctx eq last v old
  have gap := old.gap
  by_cases empty : CL (M.take (a+u)) (a+m) = []
  · exact slot.no_index H hv ht h hh ctx rise eq last v hz gap sharp empty
  have st := Broad.OldSlot.stable H hv h hh ctx rise eq last v hz gap slot empty
  have frame := Broad.StableSlot.frame H hv ht h hh ctx rise eq last v hz gap slot st
  have hr := (last.path.move last.toVisit).rank.trans_lt ctx.small
  obtain ⟨l,D,F,tail⟩ := frame.tail H hv h hr slot.inc hh
  have change := Broad.StableSlot.active H hv ht h hh ctx rise eq last v hz gap slot st frame tail
  have cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F := ⟨st,frame,tail,change⟩
  by_cases low : entry M 1 (d+s+l) ≤ entry M 1 (d+s)
  · have span := tail.span H hv h frame slot low change
    exact cnt.not_closed H hv ht h hh ctx rise eq last v hz gap slot
      (span.closed H hv h ctx rise eq last v hz gap slot sharp)
  have high : entry M 1 (d+s+l) = entry M 1 (d+s)+1 := by
    obtain ⟨A,ea,_⟩ := tail.old
    have := slot.inside
    have := v.len
    obtain ⟨mid,top⟩ := frame.source.high _ frame.left (by omega)
    obtain ⟨child,_,_⟩ := old_zero H.std top
      (show d+s+l ∈ CL (M.take (d+s+u)) (d+s+m) by simp [ea])
    have := H.inv.z1c _ _ top child
    omega
  have inner := cnt.inner H hv ht h hh ctx rise eq last v hz gap slot high sharp
  exact solve d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high inner
    (cnt.deeper H hv ht h hh ctx rise eq last v gap slot high inner)
    (cnt.must_rise H hv ht h hh ctx rise eq last v hz gap slot high sharp inner)


#print axioms RisingStep.step
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
