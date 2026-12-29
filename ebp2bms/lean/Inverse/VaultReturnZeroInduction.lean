import Inverse.VaultReturnZeroNode

/-! # Reduction to a nonempty matched row consisting entirely of high children -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


structure AllRaised (M : Mat) (rk : Bool → Nat → Nat) (x b i a u m l z' : Nat) : Prop
    extends ZeroNode M rk x b i a u m l z' where
  more : z'+1 < u
  on : Anc0 M (x+z') (x+z'+1)
  target : ZeroBridge M x b a (x+z') (a+z')
  origin : ZeroBridge M x b i (x+z') (i+z')
  all : ∀ e ∈ children M (x+z'), e < x+u →
    entry M 1 e = entry M 1 (x+z')+1 ∧ entry M 2 e = 1

theorem CountedSpan.zero_descent (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (sharp : Broad.Sharp M rk (rk true (j+s)))
    (safe : PriorSafe M)
    (high : entry M 1 (d+s+l) = entry M 1 (d+s)+1) :
    ∃ z', AllRaised M rk (d+s) (d+t+1) i a u m l z' := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := last.heart.before
  have node := cnt.deep_start H hv ht h hh ctx rise eq last v hz gap slot high
  have pt := node.toLevelTrack
  have := pt.old
  have src := pt.copy H.std v.start (by omega) (by omega) (cl_mem_children slot.first)
  have init : ZeroNode M rk (d+s) (d+t+1) i a u m l l :=
    ⟨⟨pt.path,pt.old,pt.smaller,node.rank,pt.suffixPath,pt.low,pt.high,pt.change,
      ZeroAbove.start H.std pt.parent (by omega) pt.zero,
      ZeroAbove.start H.std (pt.toLevelPoint.parent_right H.std f) (by omega) pt.bot,
      ZeroAbove.start H.std src.par (by omega) src.bot,node.mem,node.prev⟩,
      node.under,by intro gt;omega,node.fail⟩
  suffices ∀ N z', u ≤ N+z' → ZeroNode M rk (d+s) (d+t+1) i a u m l z' →
      ∃ q, AllRaised M rk (d+s) (d+t+1) i a u m l q by
    exact this u l (by omega) init
  intro N
  induction N with
  | zero => intro j' len t';have := t'.old;omega
  | succ N ih =>
    intro j' len cur
    by_cases found : ∃ e ∈ children M (d+s+j'), e < d+s+u ∧ entry M 2 e = 0
    · obtain ⟨e,ch,old,zero⟩ := found
      have low : ZeroChild M (d+s+j') e := ⟨ch,cur.left.here,zero⟩
      obtain ⟨q,A,earlier,final,ea⟩ := low.final H.std old
      have := (mem_children final.child).1
      exact ih q (by omega) (cur.next H hv ht h hh ctx rise eq last v hz gap slot cnt sharp safe high final earlier ea)
    obtain ⟨more,on,br,back⟩ :=
      (cur.toZeroTrack.resolve H hv ht h hh ctx rise eq last v hz gap slot cnt sharp cur.links).resolve_left cur.fail
    refine ⟨j',cur,more,on,br,back,?_⟩
    intro e ch old
    have ne : entry M 2 e ≠ 0 := fun eq => found ⟨_,ch,old,eq⟩
    have up := lt_of_not_ge (fun le => ne (flat_zero H.std cur.left.here le ch))
    have X := (sInvXJ_std H.std.1 H.std.2).1
    have := X.z2 e
    have := X.r1s _ _ (mem_children_iff.mp ch).2
    exact ⟨by omega,by omega⟩

def AllRaisedCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  PriorSafe M → ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ d j t s, Broad.Stage M p n rk d j t s true → Broad.Sharp M rk (rk true (j+s)) →
  ∀ c, RaisedAt M d j t s c → entry M 2 c = 1 →
    (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s) →
  ∀ i k a L P w, LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w →
  ∀ r u, FinalReplay M (d+s) (j+s) (d+t+1) i a r u P →
    HeartGap M (d+s) a (r+1) u →
  ∀ m E, OldSlot M (d+s) (d+t+1) i k a u m E →
  ∀ l D F, CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F →
    entry M 1 (d+s+l) = entry M 1 (d+s)+1 →
  ∀ z', AllRaised M rk (d+s) (d+t+1) i a u m l z' → False

theorem complete_of_all_raised (solve : AllRaisedCases) : Complete := by
  apply complete_of_prefix_rising
  intro M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high inner old up
  obtain ⟨z',cur⟩ := cnt.zero_descent H hv ht h hh ctx rise eq last v hz gap slot sharp safe high
  exact solve M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high z' cur


#print axioms CountedSpan.zero_descent
#print axioms complete_of_all_raised
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
