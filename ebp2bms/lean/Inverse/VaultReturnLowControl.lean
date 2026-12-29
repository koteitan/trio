import Inverse.VaultReturnLowBalance

/-! # All matched grandchildren are bounded by the original prefix -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L P : List T} {w E : T} {l z' : Nat}
namespace Broad

theorem LowFrame.span_of (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (f : LowFrame M p n rk x b a r u m) (slot : OldSlot M x b i k a u z' E)
    (le : z' ≤ m)
    (hc : c ∈ children (M.take (x+u)) (x+m)) (hj : x+l ∈ children (M.take (x+u)) c)
    (inc : (valuation (M.take (x+u))).o (x+l) < (valuation M).o (x+l+(a-x)))
    (rev : (valuation (M.take b)).o (x+l) ≤ (valuation M).o (x+l+(a-x))) :
    LowSpan M rk x b a u l := by
  obtain ⟨left,right⟩ := f.under H.std hv hc
  have cl := (mem_children hc).1
  have jl := (mem_children hj).2
  have := (mem_children hj).1
  rw [List.length_take] at jl
  rw [← (f.unshifted H.std hv hc hj).1] at inc
  have eq : x+l+(a-x) = a+l := by have := f.before;omega
  rw [eq] at inc rev
  have child : a+l ∈ children (M.take (a+u)) (c+(a-x)) := by
    rw [f.row hc,← eq];exact List.mem_map_of_mem hj
  rw [children_take,List.mem_filter] at child hj
  have low := (front_of H.std left.1 left.2 hj.1).2.trans f.ceiling
  refine ⟨by omega,by omega,?_,low,grand_zero H.std right.1 right.2 child.1,
    (f.rank.rank h right child.1).trans f.small,.inr inc,rev⟩
  have le' : entry M 1 (a+l) ≤ entry M 1 a := by
    have := (front_of H.std right.1 right.2 child.1).2
    have := f.ceiling
    have := f.middle
    have := f.gap.same.base f.gap.pos (by have := f.len;have := f.size;omega)
    omega
  apply grand_path H.std hv f.gap.size f.target f.right right child.1 (by omega) le' inc
  obtain ⟨R,e⟩ := slot.right
  have ord := cl_sorted (M.take (a+u)) a
  rw [e] at ord ⊢
  intro v hv'
  rcases List.mem_append.mp hv' with mem|mem
  · have := (List.pairwise_append.mp ord).2.2 v mem (a+z') (by simp)
    omega
  rw [List.mem_singleton.mp mem]
  omega



end Broad

theorem control_bumps (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (sharp : Broad.Sharp M rk (rk true (j+s)))
    (f : Broad.LowFrame M p n rk (d+s) (d+t+1) a (r+1) u z')
    (le : m ≤ z') :
    Controls M (d+s) (d+t+1) a u z' := by
  intro e he b hb
  have := (mem_children he).1
  have := (mem_children hb).1
  have := f.before
  have := f.len
  have := ctx.within
  have := (mem_children hb).2
  rw [List.length_take] at this
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d+s ≤ b)
  have old := prior_le H.std hv (by omega : d+s+l < d+s+u) f.len.le f.size
  rcases lt_or_ge ((valuation M).o (d+s+l+(a-(d+s)))) ((valuation (M.take (d+t+1))).o (d+s+l)) with lt|rev
  · exact ⟨lt.le,fun le => (lt.not_ge le).elim⟩
  rcases (old.trans rev).lt_or_eq with inc|same
  · have span := f.span_of H hv h slot le he hb inc rev
    have closed := span.closed H hv h ctx rise eq last v hz gap slot sharp
    have path := last.path.move last.toVisit
    have tie := closed.equal H hv h hh gap f.before
      (anc_between f.source.path _ (by omega) (by omega)) f.len f.size (path.rank.trans ctx.small.le)
      (fun nn lt => ctx.prior nn (lt.trans_le path.rank))
    rw [show d+s+l+(a-(d+s)) = a+l by omega,tie.1]
    exact ⟨le_rfl,fun _ => closed.outside⟩
  exact ⟨same.ge.trans old,fun _ anc =>
    (strict_range H.std hv (by omega) f.len f.size anc).not_ge (rev.trans_eq same.symm)⟩

theorem balance_bumps (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (sharp : Broad.Sharp M rk (rk true (j+s)))
    (f : Broad.LowFrame M p n rk (d+s) (d+t+1) a (r+1) u z')
    (le : m ≤ z') :
    BumpBalance M (d+s) (d+t+1) a u z' := by
  have rank := (last.path.move last.toVisit).rank
  exact f.balance H hv h hh (rank.trans_lt ctx.small)
    (fun g lt sm => sharp g lt ((sm.trans f.small).trans_le rank))
    (control_bumps H hv h hh ctx rise eq last v hz gap slot sharp f le)


#print axioms Broad.LowFrame.span_of
#print axioms control_bumps
#print axioms balance_bumps
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
