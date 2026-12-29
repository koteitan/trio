import Inverse.VaultReturnExitCompare

/-! # Eliminate the middle-index obstruction for every actual final rise -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {P L : List T} {w : T}
theorem MiddleSlot.impossible (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1) (f : MiddleSlot M (d+s) (d+t+1) i k a u m P w)
    : False := by
  obtain ⟨q,l,pair⟩ := f.pair H hv h hh ctx rise eq last v hz
  obtain ⟨rfl,low⟩ := pair.ordered H hv ht h hh ctx rise eq last v hz f
  obtain ⟨_,ge,abs⟩ := last.path.absorbs H h hh ctx.prior ctx.small rise.bottom
  rw [eq] at ge abs
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have := v.len
  have := v.finish.size
  have := last.heart.before
  have := pair.inside
  have := pair.late
  have := f.pos
  have bl : d+t+1 < M.length := by omega
  have il : i+u < M.length := by omega
  have sm := last.path.rank.trans_lt ctx.small
  have hi := last.heart.before.trans last.size
  have ot := h.sub _ hi ((h.rank _ hi).1.trans sm)
  have lt := strict_guard h last.heart.guard last.heart.before.ne'
    ((h.rank _ last.size).1.trans (last.smaller.trans sm))
  have br := rise.branch H.std hz
  have mid := (br.high _ (first_child rise.child) (by omega)).1
  have root := high_read H.std hv (by omega : d+s+(q+1) ≤ M.length) (by omega)
    (first_child rise.child) (by omega)
  have full := high_read H.std hv (by omega : d+s+(t+1-s) ≤ M.length) (by omega)
    (first_child rise.child) (by omega)
  rw [show d+s+(t+1-s) = d+t+1 by omega] at full
  rw [← full,← eq] at root
  have step := last.path.branchStep H.std hv h g rise ctx.small
    (r:=r) (fun _ h' => v.start _ (by omega)) (by omega) (by omega) root
  rw [eq] at step
  apply f.low.not_ge
  rw [f.target]
  apply exit_compare H hv h hh pair.left bl br ((g.same s ctx.within).2.2.trans rise.bottom)
    step v.start pair.inside v.len il ot ge abs (lt.trans (f.above.trans_eq f.level.symm))
    _ low ((rank_at_child h f.counted).trans sm)
  intro nil
  have old := Sibling.take (i:=i+u) H.std
  have st := Sibling.take (i:=d+t+1) H.std
  have small := f.old
  rw [f.target,o_cl_eq (consistent st.1 st.2) (hv _ bl).1.1 (mem_children pair.left.child).2,
    nil,f.level,o_cl_eq (consistent old.1 old.2) (hv _ il).1.1 (mem_children pair.right.child).2] at small
  exact small.not_ge (psi_le_psi_arg (z_le _))

theorem complete_of_old_term (remaining : OldTermCases) : Complete := by
  apply complete_of_old_cases
  intro M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v bad
  rcases bad with before|after
  · have middle := before.middle H hv ht h hh ctx rise eq last v hz
    obtain ⟨m,f⟩ := middle.align H hv h hh ctx rise eq last v
    exact f.impossible H hv ht h hh ctx rise eq last v hz
  exact remaining M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v after


#print axioms MiddleSlot.impossible
#print axioms complete_of_old_term
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
