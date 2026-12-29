import Inverse.VaultReturnIndexDepth

/-! # Only a low bump row or growth inside an existing argument remains -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



def OldBranches := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ d j t s, Stage M p n rk d j t s true → Sharp M rk (rk true (j+s)) →
  ∀ c, RaisedAt M d j t s c → entry M 2 c = 1 →
    (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s) →
  ∀ i k a L P w, LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w →
  ∀ r u, FinalReplay M (d+s) (j+s) (d+t+1) i a r u P →
    HeartGap M (d+s) a (r+1) u →
  ∀ m E, OldSlot M (d+s) (d+t+1) i k a u m E →
    (StableSlot M (d+s) (d+t+1) i k a u m ∨
      ∃ l, m ≤ l ∧ LowIndex M rk (d+s) (d+t+1) a u l) → False

theorem complete_of_old_branches (remaining : OldBranches) : Complete := by
  apply complete_of_old_term
  intro M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v old
  obtain ⟨m,E,f⟩ := old.align H hv h hh ctx eq last v
  have gap := old.gap
  apply remaining M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E f
  by_cases empty : CL (M.take (a+u)) (a+m) = []
  case neg => exact .inl (f.stable H hv h hh ctx rise eq last v hz gap empty)
  have ne := f.no_visible H hv ht h hh ctx rise eq last v hz gap empty
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have := f.inside
  have := v.len
  have hl : d+t+1 < M.length := by omega
  have br := rise.branch H.std hz
  have zero := (g.same s ctx.within).2.2.trans rise.bottom
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt ctx.small
  have abs := (path.absorbs H h hh ctx.prior ctx.small rise.bottom).2.2
  rw [eq] at abs
  have ch := f.left_child
  have mid := (br.high _ ch (by omega)).1
  have hp := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have root := read_prefix H.std hv (by omega : d+s+m < d+s+u) (mem_children ch).1 (by omega) (.inl
    (by rw [par_take M 1 _ (by omega)];exact hp))
  have full := read_prefix H.std hv (by omega : d+s+m < d+t+1) (mem_children ch).1 hl.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact hp))
  rw [← full,← eq] at root
  have step := path.branchStep H.std hv h g rise ctx.small gap.same gap.size.le v.long root
  have run := f.index_slot H hv h hh hr gap v.len hl ne
  exact .inr (run.descend H.std hv h hh hr v.finish.toFit gap br v.target zero last.heart.bottom
    v.len hl abs step)


#print axioms complete_of_old_branches
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
