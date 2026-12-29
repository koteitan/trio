import Inverse.VaultReturnSpanEnd

/-! # Reduce the whole theorem to closed low segments and high counted children -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {l : Nat} {E : T}

structure CountedSpan (M : Mat) (x b i k a r u m l : Nat) (D F : List Nat) : Prop where
  stable : StableSlot M x b i k a u m
  frame : StableFrame M x b a r u m
  tail : StableTail M x b a u m l D F
  change : Anc0 M (x+l) (x+u) ∨ (valuation (M.take (a+u))).o (a+l) < (valuation M).o (a+l)

def ClosedCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ d j t s, Broad.Stage M p n rk d j t s true → Broad.Sharp M rk (rk true (j+s)) →
  ∀ c, RaisedAt M d j t s c → entry M 2 c = 1 →
    (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s) →
  ∀ i k a L P w, LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w →
  ∀ r u, FinalReplay M (d+s) (j+s) (d+t+1) i a r u P →
    HeartGap M (d+s) a (r+1) u →
  ∀ m E, OldSlot M (d+s) (d+t+1) i k a u m E →
  ∀ l, ((∃ D F, CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F ∧
    (entry M 1 (d+s+l) = entry M 1 (d+s)+1 ∨ ClosedSpan M rk (d+s) (d+t+1) a u l)) ∨
    (∃ z, m ≤ z ∧ Broad.LowCut M p n rk (d+s) (d+t+1) a (r+1) u z l ∧
      ClosedSpan M rk (d+s) (d+t+1) a u l)) → False

theorem complete_of_closed_cases (remaining : ClosedCases) : Complete := by
  apply Broad.complete_of_segment_cases
  intro M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot alt
  have useCase := remaining M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot
  rcases alt with st|⟨z,l,le,cut⟩
  · have frame := Broad.StableSlot.frame H hv ht h hh ctx rise eq last v hz gap slot st
    have hr := (last.path.move last.toVisit).rank.trans_lt ctx.small
    obtain ⟨l,D,F,tail⟩ := frame.tail H hv h hr slot.inc hh
    have change := Broad.StableSlot.active H hv ht h hh ctx rise eq last v hz gap slot st frame tail
    apply useCase l
    refine .inl ⟨D,F,⟨st,frame,tail,change⟩,?_⟩
    by_cases low : entry M 1 (d+s+l) ≤ entry M 1 (d+s)
    · have span := tail.span H hv h frame slot low change
      exact .inr (span.closed H hv h ctx rise eq last v hz gap slot sharp)
    obtain ⟨A,ea,_⟩ := tail.old
    have := slot.inside
    have := v.len
    obtain ⟨mid,top⟩ := frame.source.high _ frame.left (by omega)
    obtain ⟨child,_,_⟩ := old_zero H.std top
      (show d+s+l ∈ CL (M.take (d+s+u)) (d+s+m) by simp [ea])
    have := H.inv.z1c _ _ top child
    exact .inl (by omega)
  have span := Broad.LowCut.span cut
  exact useCase l (.inr ⟨z,le,cut,span.closed H hv h ctx rise eq last v hz gap slot sharp⟩)


#print axioms complete_of_closed_cases
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
