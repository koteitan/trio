import Inverse.VaultReturnOpeningPeer

/-! # The two hidden subscripts coincide at a revealed high term -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L P R : List T} {w : T}

theorem FinalReplay.open_index_eq (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (f : Opened M (d+s) (d+s+m) (d+s+u))
    (same : kids (M.take (d+t+1)) (d+s) = kids (M.take (d+s+u)) (d+s) ++ R)
    (lo : (valuation M).v a < (valuation (M.take (d+t+1))).v (d+s+m)) :
    (valuation (M.take (a+u))).v (a+m) = (valuation (M.take (d+t+1))).v (d+s+m) := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := v.len
  have := f.old
  have := f.high
  have := (mem_children f.child).1
  have := ctx.within
  have hl : d+t+1 < M.length := by omega
  have ha := (h.rank _ last.size).1.trans (last.smaller.trans (last.path.rank.trans_lt ctx.small))
  have ge := (last.path.absorbs H h hh ctx.prior ctx.small rise.bottom).2.1
  have lt := ge.trans_lt (strict_guard h last.heart.guard last.heart.before.ne' ha)
  have all := last.path.move last.toVisit
  have abs := (all.absorbs H h hh ctx.prior ctx.small rise.bottom).2.2
  have stable := f.stable H.std hv v.len hl same
  have guard := le1_par1_up (le1_self (by omega : d+s < M.length))
    (par1_of_child (mem_children_iff.mp f.child).2 (by omega)) (mem_children f.child).2
  rw [all.index H.std hv h g rise ctx.small v.finish.same v.finish.size v.long
      (by omega) guard (by rw [stable];exact (lt.trans lo).le),stable,eq]
  have st := Sibling.take (i:=d+t+1) H.std
  rw [eq] at lt abs
  apply fixed_index st (prior_part hv _) (hv _ hl).1.1
    (by rw [entry_take M 2 (by omega : d+s < d+t+1),(g.same s ctx.within).2.2,rise.bottom])
    (by rw [children_take,List.mem_filter];exact ⟨f.child,decide_eq_true (by omega)⟩)
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega),f.bot]) _ (h.sub _ last.size ha) lt abs lo
  intro top
  obtain ⟨leaf,bot,_⟩ := f.leaf H.std (by omega)
  have mem : d+s+u ∈ children (M.take (d+t+1)) (d+s+m) := by
    rw [children_take,List.mem_filter];exact ⟨leaf,decide_eq_true v.len⟩
  have e := e2_of_col (bump_of_topped st mem top)
  rw [entry_take M 2 v.len,bot] at e
  contradiction


#print axioms FinalReplay.open_index_eq
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
