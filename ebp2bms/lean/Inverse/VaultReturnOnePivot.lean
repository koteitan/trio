import Inverse.VaultReturnOneLimit

/-! # Identifying a raised return with bottom zero

It is either a child or a grandchild, and its first child has
bottom one. Its middle parent is the original right root.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure HighReturn (M : Mat) (rk : Bool → Nat → Nat) (y a : Nat) : Prop where
  place : a ∈ CL M y ∨ ∃ k ∈ CL M y, a ∈ CL M k ∧ entry M 1 k = entry M 1 a
  parent : par M 1 a = some y
  bottom : entry M 2 a = 0
  first : a+1 ∈ children M a
  high : entry M 1 (a+1) = entry M 1 a+1
  top : entry M 2 (a+1) = 1
  small : rk true a < rk true y

theorem RaisedRewrite.pivot (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true)
    (bad : OutputFailure M d j t s) (rise : RaisedAt M d j t s c)
    (hz : entry M 2 c = 1) (hc : c ∈ CL (M.take (d+t+1)) (d+s))
    (w : RaisedRewrite M d j t s c k) :
    ∃ a, k ≤ a ∧ HighReturn M rk (j+s) a ∧ (valuation M).v a = (valuation M).v k ∧
      argAt (M.take (d+t+1)) (d+s) ≤ argAt M a := by
  have := ctx.window.before
  have := ctx.window.size
  have := ctx.within
  have ht := Sibling.take (i:=d+t+1) H.std
  have cons := consistent ht.1 ht.2
  have good := (hv _ (by omega : d+t+1 < M.length)).1.1
  have hr : j+s < M.length := by omega
  have hm := cl_mem_children w.child
  have hk := (mem_children hm).2
  have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp w.child).2
  have rank := (h.rank _ hr).2.1 _ hm cnt.1 cnt.2
  have high : entry M 1 (j+s) < entry M 1 k := by have := w.raised;omega
  have hp := par1_of_child (mem_children_iff.mp hm).2 high
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have witness : ∃ a, (a = k ∨ a ∈ CL M k ∧ entry M 1 a = entry M 1 k) ∧
      entry M 2 a = 0 ∧ (valuation M).v a = (valuation M).v k ∧
      argAt (M.take (d+t+1)) (d+s) ≤ argAt M a := by
    by_cases hz' : entry M 2 k = 0
    · exact ⟨_,.inl rfl,hz',rfl,w.reaches⟩
    have path : Anc0 (M.take (d+t+1)) c (d+t) :=
      (anc0_congr_le (B:=d+t) (fun _ h => par_take M 0 _ (by omega : _ < d+t+1)) le_rfl).mpr rise.path
    obtain ⟨e,b,hot,eq⟩ := last_step ht good hc path (by rw [List.length_take];omega)
    obtain ⟨a,ha,bot,mid,v,ge⟩ := one_child_reaches H h hh
      (fun nn h => ctx.prior nn (h.trans rank)) hm high (by have := X.z2 k;omega)
      (rank.trans ctx.small) hot w.lower (eq.symm.trans_le w.reaches)
    exact ⟨a,.inr ⟨ha,mid⟩,bot,v,eq.trans_le ge⟩
  obtain ⟨a,place,bot,eq,ge⟩ := witness
  have facts : k ≤ a ∧ a < M.length ∧ par M 1 a = some (j+s) ∧ rk true a < rk true (j+s) := by
    rcases place with rfl|⟨ha,mid⟩
    · exact ⟨le_rfl,hk,hp,rank⟩
    have child := cl_mem_children ha
    obtain ⟨ka,al⟩ := mem_children child
    have cnt' : Counted M k a := of_decide_eq_true (List.mem_filter.mp ha).2
    exact ⟨ka.le,al,par1_same_of_eq al (mem_children_iff.mp child).2 mid hp,
      ((h.rank _ hk).2.1 _ child cnt'.1 cnt'.2).trans rank⟩
  obtain ⟨ka,al,par,small⟩ := facts
  have lim := w.limit H hv h ctx bad rise hz hc
  rw [← eq] at lim
  have non : ¬ Thin M a := by
    intro thin
    have bound := thin.argument H h hh (good.ot_v _ (mem_children (cl_mem_children hc)).2)
      al (small.trans ctx.small) (fun nn hr => ctx.prior nn (hr.trans small)) lim
    exact bound.not_ge ((counted_floor cons good hc).trans ge)
  have first : a+1 ∈ children M a := by
    by_contra hn
    exact non ⟨bot,fun _ h => (hn (first_child h)).elim⟩
  have h₂ : entry M 2 (a+1) ≠ 0 := fun hz => non (thin_of_first H.std bot hz)
  have h₁ : entry M 1 a < entry M 1 (a+1) := by
    by_contra! le
    have level : Level M a := ⟨bot,fun _ hc => (child_mid H.std first hc (mem_children hc).1).trans le⟩
    exact h₂ (level.child_zero H.std first)
  have := X.r1s _ _ (mem_children_iff.mp first).2
  have := X.z2 (a+1)
  refine ⟨a,ka,⟨?_,par,bot,first,by omega,by omega,small⟩,eq,ge⟩
  rcases place with rfl|⟨ha,mid⟩
  · exact .inl w.child
  exact .inr ⟨_,w.child,ha,mid.symm⟩

#print axioms RaisedRewrite.pivot
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
