import Inverse.VaultReturnExitFloor

/-! # A reversal cannot occur at the paired exit indices -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {D U F : T}
theorem LevelGap.next (gap : LevelGap D U F) (hs : standard M) (hg : Good3 M (valuation M))
    (f : BranchExit M i d c)
    (base : (valuation M).v i = D) (u : isOT U = true) (lt : D < U)
    (big : F ≤ shf D U ((valuation M).v c)) : c+1 < M.length := by
  subst D
  have h := f.size
  by_contra! le
  have he : upg M c = none := by unfold upg;rw [if_pos (by omega)]
  have ot := hg.ot_v _ ((mem_children f.child).1.trans (mem_children f.child).2)
  have := par1_entry_lt f.par
  have eq : (valuation M).v c = add ((valuation M).v i) one := by
    rw [(consistent hs.1 hs.2 _ h).2,vRhs,if_neg (by omega),if_pos f.bot,he,f.par]
    exact sf_ot (isOT_add ot isOT_one)
  obtain ⟨W,_,r,lo⟩ := gap.repr
  rw [eq,r,shf_add ot u lt ot isOT_one le_rfl,shf_self,sh_one] at big
  exact big.not_gt (add_lt_add_left _ ((show one < omega one by decide).trans_le lo))



variable {B L P : List T} {w : T} {l : Nat}

def ExitCross (M : Mat) (x b i a u q : Nat) :=
  (valuation M).v (i+q) < (valuation (M.take b)).v (x+q) ∧
  (valuation (M.take b)).v (x+q) ≤
    shf ((valuation M).v i) ((valuation M).v a) ((valuation (M.take (i+u))).v (i+q))

theorem ExitPair.no_cross (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (last : LastRise M rk y B i k a L P w) (v : FinalReplay M x y b i a r u P)
    (f : MiddleSlot M x b i k a u m P w) (g : ExitPair M x b i a u m q l)
    (br : HighBranch M x (b-1)) (zero : entry M 2 x = 0) (bl : b < M.length)
    (le : (valuation (M.take b)).v x ≤ (valuation M).v i)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v i))
    (ab' : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a)) :
    ¬ ExitCross M x b i a u q := by
  rintro ⟨low,big⟩
  obtain ⟨ck,bound⟩ := g.floor H hv ht h hh prev hr last v f
  have hs := H.std
  have := last.heart.before
  have := v.finish.size
  have := v.len
  have := g.inside
  have il : i+u < M.length := by omega
  have sa := (h.rank _ last.size).1.trans (last.smaller.trans hr)
  have lt := strict_guard h last.heart.guard last.heart.before.ne' sa
  have vu := h.sub _ last.size sa
  have high := bound.trans_lt low
  obtain ⟨j,hj,jl,eq⟩ := g.left_value hs hv v bl il.le br zero
  have gap := br.level hs hv bl lt.le ab ab' hj jl (high.trans_eq eq)
  rw [← eq] at gap
  have ch := cl_mem_children f.counted
  have := f.inside
  have mid := (v.source.high _ ch (by omega)).1
  have root := read_prefix hs hv (by omega : i+m < i+u) (mem_children ch).1 il.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact par1_of_child (mem_children_iff.mp ch).2 (by omega)))
  have more := gap.next (Sibling.take hs) (hv _ il).1.1 g.right root vu lt big
  rw [List.length_take] at more
  have before : q+1 < u := by omega
  obtain ⟨hc,jump⟩ := g.right.span.2.2.2.2.2 (by omega) (by omega)
  obtain ⟨hc',jump'⟩ := g.left.span.2.2.2.2.2 (by have := g.same before;omega) (by have := g.same before;omega)
  have ru := g.rank hs hv h.rank il.le f.counted
  have pos := par1_entry_lt g.right.span.2.2.2.1
  have bot := g.right.span.2.2.2.2.1
  have hl : i+q < M.length := by omega
  have small := (((h.rank _ hl).2.2 (by omega)).2.1 bot _ jump).trans ru
  rw [upgraded h hl (ru.trans hr) (by omega) bot jump] at low
  rw [left_jump hs hv il (by omega : i+q+1 < i+u) jump] at big
  obtain rfl := g.same before
  rw [left_jump hs hv bl (by omega : x+q+1 < b) jump'] at low high big
  have run : TripleRun M rk x b i k a u (q+1) :=
    ⟨hc',hc,before,fun e => e.before_counted hs last.child ck jump hl,small,low,high,big⟩
  exact run.impossible H hv ht h hh prev hr last v br zero bl le ab ab'



def ExitTransfer := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ d j t s, Stage M p n rk d j t s true → Sharp M rk (rk true (j+s)) →
  ∀ c, RaisedAt M d j t s c → entry M 2 c = 1 →
    (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s) →
  ∀ i k a L P w, LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w →
  ∀ r u, FinalReplay M (d+s) (j+s) (d+t+1) i a r u P →
  ∀ m q l, MiddleSlot M (d+s) (d+t+1) i k a u m P w →
    ExitPair M (d+s) (d+t+1) i a u m q l →
    ExitCross M (d+s) (d+t+1) i a u q

def OldTermCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ d j t s, Stage M p n rk d j t s true → Sharp M rk (rk true (j+s)) →
  ∀ c, RaisedAt M d j t s c → entry M 2 c = 1 →
    (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s) →
  ∀ i k a L P w, LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w →
  ∀ r u, FinalReplay M (d+s) (j+s) (d+t+1) i a r u P →
    OldTerm M (d+s) a r u P w → False

theorem complete_of_transfer (transfer : ExitTransfer) (remaining : OldTermCases) : Complete := by
  apply complete_of_old_cases
  intro M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v bad
  rcases bad with before|after
  · have middle := before.middle H hv ht h hh ctx rise eq last v hz
    obtain ⟨m,f⟩ := middle.align H hv h hh ctx rise eq last v
    obtain ⟨q,l,g⟩ := f.pair H hv h hh ctx rise eq last v hz
    have cross := transfer M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v m q l f g
    obtain ⟨_,le,ab⟩ := last.path.absorbs H h hh ctx.prior ctx.small rise.bottom
    have ab' := ((last.path.move last.toVisit).absorbs H h hh ctx.prior ctx.small rise.bottom).2.2
    rw [eq] at le ab ab'
    have := ctx.window.size
    have := ctx.window.before
    exact g.no_cross H hv ht h hh (fun nn h' => ctx.prior nn (h'.trans_le last.path.rank))
      (last.path.rank.trans_lt ctx.small) last v f (rise.branch H.std hz)
      (((ctx.window.same s ctx.within).2.2).trans rise.bottom) (by omega) le ab ab' cross
  exact remaining M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v after

#print axioms complete_of_transfer
#print axioms ExitPair.no_cross
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
