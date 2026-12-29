import Inverse.VaultReturnOneSlot

/-! # A rewrite at a strictly lower subscript must still be raised -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



def argAt (M : Mat) (x : Nat) := t2B ((valuation M).v x) (valuation M) (CL M x)

structure RaisedRewrite (M : Mat) (d j t s c k : Nat) : Prop where
  child : k ∈ CL M (j+s)
  raised : entry M 1 k = entry M 1 (j+s)+1
  higher : (valuation M).v (j+s) < (valuation M).v k
  lower : (valuation M).v k < (valuation (M.take (d+t+1))).v c
  reaches : argAt (M.take (d+t+1)) (d+s) ≤ argAt M k

theorem OutputFailure.last_rewrite (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (bad : OutputFailure M d j t s) (hz : entry M 2 (j+s) = 0)
    (grow : (valuation (M.take (d+t))).o (d+s) < (valuation (M.take (d+t+1))).o (d+s))
    (hc : c ∈ CL (M.take (d+t+1)) (d+s)) {P R : List T}
    (left : kids (M.take (d+t+1)) (d+s) = P ++ [(valuation (M.take (d+t+1))).o c])
    (right : kids M (j+s) = P ++ R)
    (small : ∀ e ∈ R, e < (valuation (M.take (d+t+1))).o c)
    {F : Nat → Prop} (src : ∀ e ∈ R, ∃ k ∈ CL M (j+s), F k ∧ (valuation M).o k = e) :
    ∃ k, F k ∧ RaisedRewrite M d j t s c k := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have hs := Sibling.take (i:=d+t+1) H.std
  have cons := consistent hs.1 hs.2
  have valid := (hv _ (by omega : d+t+1 < M.length)).1.1
  have hl : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have hr : j+s < M.length := by omega
  have hcl := (mem_children (cl_mem_children hc)).2
  obtain ⟨b,eb⟩ := o_psi_sub cons hcl
  rw [sf_ot (valid.ot_v _ hcl)] at eb
  rw [eb] at left small
  by_contra! no
  apply bad.unsplit
  refine ⟨P,[],R,_,b,left,right,?_⟩
  intro a y hy
  refine ⟨small _ hy,?_⟩
  intro trig ge lt
  obtain ⟨k,hk,hF,ek⟩ := src _ hy
  have child := cl_mem_children hk
  have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp hk).2
  have rank := (h.rank _ hr).2.1 _ child cnt.1 cnt.2
  have hk' := (mem_children child).2
  have out := (output h hh hk' (rank.trans ctx.small)).1
  rw [ek] at out
  obtain ⟨rfl,rfl,_⟩ := psi.inj out
  by_contra! big
  have row : Row (kids (M.take (d+t+1)) (d+s)) := cl_vals cons valid hl
  rw [left] at row
  have hot := (row.1 _ (List.mem_append_right _ List.mem_cons_self)).1
  have reaches : argAt (M.take (d+t+1)) (d+s) ≤ argAt M k := by
    change spArg _ z (sumN (kids (M.take (d+t+1)) (d+s))) ≤ _
    rw [left,← bad.equal,(row_append (a:=(valuation M).v (j+s)) row).2,sumN_single hot]
    exact big
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have low : entry M 1 (j+s) ≤ entry M 1 k := le_of_not_gt fun lt =>
    ge.not_gt (child_below_parent H h hh ctx.prior child ((h.rank _ hk').1.trans rank) ctx.small lt)
  rcases lt_or_eq_of_le low with high|eq
  · apply no k hF
    have hp := (mem_children_iff.mp child).2
    have := X.r1s _ _ hp
    exact ⟨hk,by omega,h.higher _ k (j+s) le_rfl (((h.rank _ hk').1.trans rank).trans ctx.small)
      hk' (by omega) (par1_of_child hp high),lt,reaches⟩
  have eqv := le_antisymm (ctx.lower_tail H h hh hz hk eq.symm.le) ge
  have f : Immediate M (j+s) k :=
    ⟨child,eq,hz,of_not_not fun hn => (row_two H.std hk hn).ne eq⟩
  have gt : (valuation M).o k < (valuation (M.take (d+t+1))).o (d+s) := by
    rcases ctx.peer_bound H hv h sharp bad.active f with le|⟨gt,_⟩
    · exact le.trans_lt grow
    exact gt
  apply gt.not_ge
  rw [ek,o_cl_eq cons valid hl]
  change psi ((valuation (M.take (d+t+1))).v (d+s)) (argAt (M.take (d+t+1)) (d+s)) z ≤
    psi ((valuation M).v k) (argAt M k) z
  rw [eqv,bad.equal]
  exact psi_le_psi_arg reaches

#print axioms OutputFailure.last_rewrite
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
