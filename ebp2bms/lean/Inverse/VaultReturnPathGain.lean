import Inverse.VaultReturnPathEnd

/-! # An uncounted raised child forces a strict gain at the previous counted child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem RaisedAt.unseen (hs : standard M) (rise : RaisedAt M d j t s c)
    (hl : c < a) (hn : c ∉ CL (M.take a) (d+s)) :
    upg M (c-1) = some c ∧ topped (M.take a) c = true := by
  have hm := (mem_children rise.child).1
  have hS := Sibling.take (i:=a) hs
  have hc : ¬ Counted (M.take a) (d+s) c := by
    intro cnt
    exact hn (List.mem_filter.mpr ⟨by rw [children_take,List.mem_filter]
                                      exact ⟨rise.child,decide_eq_true hl⟩,decide_eq_true cnt⟩)
  have ne : col (M.take a) c ≠ Ytosk.bump (M.take a) (d+s) := by
    rw [col_take M hl,bump_take M (by omega)]
    intro e
    have := bump_e1 e
    have := rise.rise
    omega
  obtain ⟨hup,ht⟩ := (not_counted_iff hc).resolve_left ne
  have hj := (upg_prev_of_topped (sInvXJ_std hS.1 hS.2).1.toSInv.uat hup ht).2
  rw [upg_take M (by omega)] at hj
  exact ⟨hj,ht⟩

theorem Fence.earlier_jump (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (f : Fence M d j t s r) (htop : topped (M.take (d+t+1)) (d+r+1) = true)
    (lt : r+1 < t) (hl : rk false (j+r) < rk true (j+s)) : pathLt M d j t r false := by
  have g := f.window
  have := g.before
  have := g.size
  have := f.limits
  apply f.jump_step hv h (by omega : s ≤ r) lt (by omega : s ≤ r+1)
    (hl.trans ctx.small) (by simpa only [← Nat.add_assoc] using f.jump)
  intro sm
  have sub := ctx.desc lt (sm.trans hl)
  obtain ⟨b,hb,path⟩ := child_toward f.rise.path (by omega) (by omega)
  have := path.le
  have mem : b ∈ children (M.take (d+t+1)) (d+r+1) := by
    rw [children_take,List.mem_filter];exact ⟨hb,decide_eq_true (by omega)⟩
  have e := bump_of_topped (Sibling.take H.std) mem htop
  rw [col_take M (by omega),bump_take M (by omega)] at e
  apply sub.strict_weight_call H hv h hh (fun g h' small => sharp g h' (small.trans (sm.trans hl)))
    (b:=b) _ (.inl path)
  rw [← Nat.add_assoc]
  exact ⟨hb,e⟩

theorem Fence.gain (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (f : Fence M d j t s r) (bad : OutputFailure M d j t s)
    (hn : d+r+1 ∉ CL (M.take (d+t)) (d+s))
    (top : topped (M.take (d+t+1)) (d+r+1) = true) :
    ∃ A b, CL (M.take (d+t)) (d+s) = A ++ [b] ∧ b ≤ d+r ∧
      (valuation M).o (shk d (j-d) b) < (valuation (M.take (d+t+1))).o b := by
  obtain ⟨A,b,he,le,hp⟩ := f.last_path hn
  refine ⟨A,b,he,le,f.walk H hv h hh ctx sharp ?_ he le hp⟩
  intro hl
  rcases lt_or_eq_of_le (show r+1 ≤ t by have := f.limits;omega) with lt|eq
  · exact f.earlier_jump H hv h hh ctx sharp top lt hl
  exact f.final_jump H hv h ctx bad eq

#print axioms Fence.gain
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
