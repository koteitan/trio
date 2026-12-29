import Inverse.VaultReturnDeepStep

/-! # Reduce at arbitrary depth to an entirely rising row -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem DeepInside.first_high (H : Data M p) (hv : Prior M)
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
    (_high : entry M 1 (d+s+l) = entry M 1 (d+s)+1)
    (cur : DeepInside M rk (d+s) (d+t+1) i a u m l z') : entry M 2 (d+s+z'+1) = 1 := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := last.heart.before
  have := (sInvXJ_std H.std.1 H.std.2).1.z2 (d+s+z'+1)
  have pt := cur.toLevelTrack
  have old := cur.more
  by_contra bad
  have bot : entry M 2 (d+s+z'+1) = 0 := by omega
  have src := pt.copy H.std v.start (by omega) (by omega) (cl_mem_children slot.first)
  have tr : ThinTrack M rk (d+s) (d+t+1) i a u m z' :=
    ⟨pt.path,pt.old,pt.smaller,cur.rank,pt.suffixPath,pt.low,pt.high,pt.change,
     ThinAbove.start H.std pt.parent (by omega) (thin_of_first H.std pt.zero bot),
     ThinAbove.start H.std (pt.toLevelPoint.parent_right H.std f) (by omega)
       (thin_of_first H.std pt.bot ((e2_of_col (gap.same _ old)).trans bot)),
     ThinAbove.start H.std src.par (by omega) (thin_of_first H.std src.bot
       ((e2_of_col (v.start _ old)).trans bot)),cur.mem,cur.prev⟩
  have links : ThinLinks M (d+s) (d+t+1) i a z' := by
    intro gt
    have := T0H10Core.par1_row_eq_succ (sInvXJ_std H.std.1 H.std.2).1.r1s pt.parent
    omega
  exact cur.fail (tr.close H hv ht h hh ctx rise eq last v hz gap slot cnt sharp links safe)

theorem CountedSpan.deepest (H : Data M p) (hv : Prior M)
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
    ∃ z', DeepInside M rk (d+s) (d+t+1) i a u m l z' ∧
      entry M 2 (d+s+z'+1) = 1 ∧
      ∀ e ∈ children M (d+s+z'), e < d+s+u → entry M 1 (d+s+z') < entry M 1 e := by
  have init := cnt.deep_start H hv ht h hh ctx rise eq last v hz gap slot high
  suffices ∀ N z', u ≤ N+z' → DeepNode M rk (d+s) (d+t+1) i a u m l z' →
      ∃ q, DeepInside M rk (d+s) (d+t+1) i a u m l q ∧
        entry M 2 (d+s+q+1) = 1 ∧
        ∀ e ∈ children M (d+s+q), e < d+s+u → entry M 1 (d+s+q) < entry M 1 e by
    exact this u l (by omega) init
  intro N
  induction N with
  | zero => intro j' len t';have := t'.old;omega
  | succ N ih =>
    intro j' len node
    have cur := node.inside H hv ht h hh ctx rise eq last v hz gap slot cnt sharp
    by_cases all : ∀ e ∈ children M (d+s+j'), e < d+s+u → entry M 1 (d+s+j') < entry M 1 e
    · exact ⟨j',cur,cur.first_high H hv ht h hh ctx rise eq last v hz gap slot cnt sharp safe high,all⟩
    push Not at all
    obtain ⟨e,ch,old,lo⟩ := all
    have flat : FlatChild M (d+s+j') e := ⟨ch,lo,node.zero⟩
    obtain ⟨q,A,earlier,final,ea⟩ := flat.final H.std old
    have := (mem_children final.child).1
    exact ih q (by omega) (cur.next H hv ht h hh ctx rise eq last v hz gap slot cnt sharp safe high final earlier ea)

def DeepestCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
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
  ∀ z', DeepInside M rk (d+s) (d+t+1) i a u m l z' →
    entry M 2 (d+s+z'+1) = 1 →
    (∀ e ∈ children M (d+s+z'), e < d+s+u → entry M 1 (d+s+z') < entry M 1 e) → False

theorem complete_of_deepest (solve : DeepestCases) : Complete := by
  apply complete_of_guarded
  intro M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high inner old up top guard
  obtain ⟨z',cur,first,all⟩ := cnt.deepest H hv ht h hh ctx rise eq last v hz gap slot sharp safe high
  exact solve M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high z' cur first all


#print axioms DeepInside.first_high
#print axioms CountedSpan.deepest
#print axioms complete_of_deepest
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
