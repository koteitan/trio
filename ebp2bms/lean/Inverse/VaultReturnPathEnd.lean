import Inverse.VaultReturnPathStrict

/-! # At the first difference the forward upgrade disappears -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace Fence
variable (f : Fence M d j t s r)
include f

theorem no_right_jump (eq : r+1 = t) :
    par M 1 (j+r) = some (j+s) ∧ upg M (j+r) = none := by
  have g := f.window
  have := f.limits
  have := g.size
  have := g.before
  have hpar : par M 1 (j+r) = some (j+s) := by
    obtain ⟨a,ea⟩ := Nat.exists_eq_add_of_le (by omega : s ≤ r)
    have e := f.lift.weak (a:=a) (b:=0) (by omega) (by
      rw [Nat.add_assoc,← ea,Nat.add_zero,par_take M 1 _ (by omega),f.source.1])
    rwa [Nat.add_assoc,← ea,Nat.add_zero,par_take M 1 _ (by omega)] at e
  refine ⟨hpar,?_⟩
  have X := (sInvXJ_std g.std.1 g.std.2).1
  have := g.offset g.std
  have := (g.same s (by omega)).1
  have := (g.same r (by omega)).2.1
  have := X.r0p _ _ (mem_children_iff.mp f.rise.child).2
  obtain ⟨m,hm,_,ec,_⟩ := upg_spec f.jump
  rw [f.source.1] at hm
  cases hm
  have := e1_of_col ec
  have := e2_of_col ec
  have := f.rise.bottom
  have := (g.same s (by omega)).2.2
  have hd := g.drop
  rw [entry_col M (j+t)] at hd
  simp only [TRIO.collt,← eq,← Nat.add_assoc] at hd
  unfold upg
  rw [hpar]
  split
  · rfl
  dsimp only
  rw [if_neg (by
    intro h
    have := e0_of_col h.2
    have := e1_of_col h.2
    have := e2_of_col h.2
    omega),upgClimb_find]
  cases he : List.find? _ _ with
  | none => rfl
  | some a =>
    have h := List.find?_some he
    simp only [decide_eq_true_eq] at h
    have := e0_of_col h.2.1
    omega

theorem final_jump (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (bad : OutputFailure M d j t s)
    (eq : r+1 = t) : pathLt M d j t r false := by
  have g := f.window
  have := f.limits
  have := g.size
  have := g.before
  obtain ⟨hp,hn⟩ := f.no_right_jump eq
  have hr : j+r < M.length := by omega
  have h₁ := par1_entry_lt hp
  have h₂ := (g.same r (by omega)).2.2.symm.trans f.source.2
  have sub := h.sub _ (by omega : j+s < M.length) ((h.rank _ (by omega)).1.trans ctx.small)
  have hR : (valuation M).v (j+r) = add ((valuation M).v (j+s)) one := by
    rw [(h.cons _ hr).2,vRhs,if_neg (by omega : entry M 1 (j+r) ≠ 0),if_pos h₂,hp,hn]
    exact sf_ot (isOT_add sub isOT_one)
  have ht := Sibling.take (i:=d+t+1) H.std
  have hL : d+r+1 < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have hg := (hv _ (by omega : d+t+1 < M.length)).1.1
  have hz : entry (M.take (d+t+1)) 2 (d+r+1) ≠ 0 := by
    rw [entry_take M 2 (by omega)]
    have := upg_target_e2 f.jump
    omega
  have he : entry (M.take (d+t+1)) 1 (d+r+1) ≠ 0 := by
    rw [entry_take M 1 (by omega)]
    have := f.rise.rise
    omega
  have par' : par (M.take (d+t+1)) 1 (d+r+1) = some (d+s) := by
    rw [par_take M 1 _ (by omega)]
    exact par1_of_child (mem_children_iff.mp f.rise.child).2 (by have := f.rise.rise;omega)
  have em : children (M.take (d+t+1)) (d+r+1) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    obtain ⟨lo,hi⟩ := mem_children hk
    rw [List.length_take] at hi
    omega
  change (valuation M).v (j+r) < (valuation (M.take (d+t+1))).v (d+r)
  rw [hR,left_jump H.std hv (by omega : d+t+1 < M.length) (by omega) f.jump,
    ((consistent ht.1 ht.2) _ hL).2,vRhs,if_neg he,if_neg hz,par',em,List.map_nil]
  change _ < sf (add ((valuation (M.take (d+t+1))).v (d+s)) (omega (sumN [one])))
  rw [← bad.equal,sumN_single isOT_one,sf_ot (isOT_add sub (isOT_omega isOT_one))]
  exact add_lt_add_left _ (by decide)
end Fence

#print axioms Fence.final_jump
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
