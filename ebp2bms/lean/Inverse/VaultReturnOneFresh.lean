import Inverse.VaultReturnOnePivot

/-! # First difference at a new raised and counted leaf

After the last old output agrees, any new high argument on the
right must be at a bottom-zero child with successor subscript.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Stage.new_shape (H : Data M p)
    (ctx : Stage M p n rk d j t s true) (ha : d+t ∈ children M (d+s))
    (hk : k ∈ children M (j+s)) (hle : j+t ≤ k) :
    entry M 1 k ≤ entry M 1 (j+s) ∨
      entry M 1 k = entry M 1 (j+s)+1 ∧ entry M 2 k = 0 := by
  have g := ctx.window
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hu := ctx.direct_at H ha (anc_between (anc0_of_child hk) _ (by have := ctx.within;omega) hle)
  have := g.offset H.std
  have := (g.same s ctx.within).1
  have := (g.same s ctx.within).2.1
  have := X.r0p _ _ (mem_children_iff.mp ha).2
  have := X.r0p _ _ (mem_children_iff.mp hu).2
  have := X.r0p _ _ (mem_children_iff.mp hk).2
  have := X.r1s _ _ (mem_children_iff.mp ha).2
  have := X.z2 (d+t)
  have hd := g.drop
  rw [entry_col M (j+t)] at hd
  have he := AQS.sib_colLe X.loc.1 hu hk hle
  rw [entry_col M k,entry_col M (j+t)] at he
  simp only [TRIO.collt,colLe] at hd he
  omega

theorem OutputFailure.new_counted (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (bad : OutputFailure M d j t s) (rise : RaisedAt M d j t s (d+t))
    (hz : entry M 2 (d+t) = 1) (hc : d+t ∈ CL (M.take (d+t+1)) (d+s))
    (hf : Fresh M d j t s) :
    ∃ k, j+t ≤ k ∧ RaisedRewrite M d j t s (d+t) k ∧
      (valuation M).v k = add ((valuation M).v (j+s)) Ytosk.one ∧ HighReturn M rk (j+s) k := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have hu := bad.direct_right H hv h hh ctx rise.child hc
  obtain ⟨P,R,left,right,all⟩ := Chain.fresh_lists H.std hv g ctx.within hc hu hf
  have ht := Sibling.take (i:=d+t+1) H.std
  have hl : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have hr : j+s < M.length := by omega
  have cons := consistent ht.1 ht.2
  have hg := (hv _ (by omega : d+t+1 < M.length)).1.1
  have hm := cl_mem_children hc
  have ha' := (mem_children hm).2
  have hp := (mem_children_iff.mp hm).2
  have he : entry (M.take (d+t+1)) 1 (d+s) < entry (M.take (d+t+1)) 1 (d+t) := by
    rw [entry_take M 1 (by omega),entry_take M 1 (by omega)]
    have := rise.rise
    omega
  have hpar := par1_of_child hp he
  have ready : Ready (M.take (d+t+1)) (valuation (M.take (d+t+1)))
      (Classical.choose (rk_std ht.1 ht.2)) (d+s) :=
    ⟨cons,Classical.choose_spec (rk_std ht.1 ht.2),hl,
      fun a ha _ => hg.ot_v a ha,fun a ha _ => hg.ot_o a ha⟩
  have hgt := ready.minimum hc (by omega) (by rw [entry_take M 2 (by omega : d+t < d+t+1),hz];decide)
  rw [hpar] at hgt
  change add ((valuation (M.take (d+t+1))).v (d+s)) (omega Ytosk.one) ≤ _ at hgt
  rw [← bad.equal] at hgt
  have cut : (M.take (d+t+1)).take (d+t) = M.take (d+t) :=
    by rw [List.take_take,min_eq_left (by omega)]
  have data : Data (M.take (d+t+1)) (d+t) :=
    ⟨ht,by rw [List.length_take];omega,by rw [cut];exact (hv _ (by omega)).1.1⟩
  have grow := strict_append data hg (by omega : d+s < d+t)
    (by rw [cut];exact cl_snoc H.std hv rise.child hc)
  rw [cut] at grow
  have small : ∀ e ∈ R, e < (valuation (M.take (d+t+1))).o (d+t) := by
    intro e hm
    obtain ⟨k,hk,hk',rfl⟩ := all _ hm
    have child := cl_mem_children hk
    have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp hk).2
    have rank := (h.rank _ hr).2.1 _ child cnt.1 cnt.2
    rw [(output h hh (mem_children child).2 (rank.trans ctx.small)).1,o_cl_eq cons hg ha']
    apply psi_lt_psi_z_iff.mpr
    left
    apply lt_of_lt_of_le _ hgt
    rcases ctx.new_shape H rise.child child hk' with low|⟨eq,zero⟩
    · exact (ctx.lower_tail H h hh rise.bottom hk low).trans_lt (lt_add_principal _ _ _)
    rw [raised_one H h child ((h.rank _ hr).1.trans ctx.small) zero (by omega)]
    exact add_lt_add_left _ (by decide)
  obtain ⟨k,le,w⟩ := bad.last_rewrite H hv h hh ctx sharp rise.bottom grow hc left right small
    (F:=fun k => j+t ≤ k) (by
      intro e he
      obtain ⟨k,hk,hle,eq⟩ := all _ he
      exact ⟨_,hk,hle,eq.symm⟩)
  have child := cl_mem_children w.child
  have := w.raised
  have bot := ((ctx.new_shape H rise.child child le).resolve_left (by omega)).2
  have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp w.child).2
  have rank := (h.rank _ hr).2.1 _ child cnt.1 cnt.2
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have h₂ : entry M 2 (k+1) ≠ 0 := fun h₂ =>
    w.not_thin H hv h hh ctx bad rise hz hc (thin_of_first H.std bot h₂)
  have hfirst : k+1 ∈ children M k := by
    by_contra hn
    exact w.not_thin H hv h hh ctx bad rise hz hc ⟨bot,fun _ h => (hn (first_child h)).elim⟩
  have h₁ : entry M 1 k < entry M 1 (k+1) := by
    by_contra! l
    have level : Level M k := ⟨bot,fun _ hc => (child_mid H.std hfirst hc (mem_children hc).1).trans l⟩
    exact h₂ (level.child_zero H.std hfirst)
  have := X.r1s _ _ (mem_children_iff.mp hfirst).2
  have := X.z2 (k+1)
  exact ⟨k,le,w,raised_one H h child ((h.rank _ hr).1.trans ctx.small) bot (by omega),
    .inl w.child,par1_of_child (mem_children_iff.mp child).2 (by omega),bot,hfirst,by omega,by omega,rank⟩

#print axioms OutputFailure.new_counted
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
