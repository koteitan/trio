import Inverse.VaultReturnLateDescent

/-! # A late raised child reaching the previous step must itself start high -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Overrun.raised (hs : standard M) (g : Chain M d j t)
    (bad : Overrun M d j t s) : RaisedAt M d j t s (d+t) := by
  have := g.before
  have := g.size
  obtain ⟨A,c,he,_⟩ := bad.last
  have hc : c ∈ CL (M.take (d+t)) (d+s) := by simp [he]
  obtain ⟨hx,hl⟩ := mem_children (cl_mem_children hc)
  rw [List.length_take] at hl
  have late : s+1 < t := by omega
  have hr := child_mid hs (first_child bad.child) bad.child (mem_children bad.child).1
  have := bad.rise
  have := (g.same s (by omega)).2.1
  have eq := (g.same (s+1) late).2.1
  simp only [← Nat.add_assoc] at eq
  exact ⟨late,by omega,bad.bottom,bad.child,.refl _,bad.rise⟩

theorem LateHit.pivot (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (bad : Overrun M d j t s)
    (hit : LateHit M d j t s k) :
    HighReturn M rk (j+s) k ∧
    ∃ b, (∃ A, CL (M.take (d+t)) (d+s) = A ++ [b]) ∧
      add ((valuation M).v k) (omega one) ≤ (valuation (M.take (d+t+1))).v b := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  obtain ⟨A,c,he,_⟩ := bad.last
  have ht := Sibling.take (i:=d+t+1) H.std
  have hl : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have hr : j+s < M.length := by omega
  have cons := consistent ht.1 ht.2
  have hg := (hv _ (by omega : d+t+1 < M.length)).1.1
  have hc : c ∈ CL (M.take (d+t)) (d+s) := by simp [he]
  have lt := (mem_children (cl_mem_children hc)).2
  rw [List.length_take] at lt
  have hs := cl_snoc H.std hv bad.child bad.counted
  have hm : c ∈ CL (M.take (d+t+1)) (d+s) := by simp [hs,hc]
  obtain ⟨mid,hz⟩ := (bad.raised H.std g).before_high H.std bad.top hc (by omega)
  have hp := (mem_children_iff.mp (cl_mem_children hm)).2
  have hcl := (mem_children (cl_mem_children hm)).2
  have hmid : entry (M.take (d+t+1)) 1 (d+s) < entry (M.take (d+t+1)) 1 c := by
    rw [entry_take M 1 (by omega),entry_take M 1 (by omega)]
    omega
  have ready : Ready (M.take (d+t+1)) (valuation (M.take (d+t+1)))
      (Classical.choose (rk_std ht.1 ht.2)) (d+s) :=
    ⟨cons,Classical.choose_spec (rk_std ht.1 ht.2),hl,
      fun a ha _ => hg.ot_v a ha,fun a ha _ => hg.ot_o a ha⟩
  have hgt := ready.minimum hm (by omega) (by rw [entry_take M 2 (by omega : c < d+t+1),hz];decide)
  rw [par1_of_child hp hmid] at hgt
  have child := cl_mem_children hit.child
  have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp hit.child).2
  have rank := (h.rank _ hr).2.1 _ child cnt.1 cnt.2
  have high : entry M 1 (j+s) < entry M 1 k := by have := hit.raised;omega
  have lim : add ((valuation M).v k) (omega one) ≤ (valuation (M.take (d+t+1))).v c := by
    rw [raised_one H h child ((h.rank _ hr).1.trans ctx.small) hit.bottom high,add_assoc',
      show add one (omega one) = omega one by decide,bad.equal]
    exact hgt
  refine ⟨?_,c,⟨A,he⟩,lim⟩
  have floor : Om ((valuation (M.take (d+t+1))).v c) ≤ oldArg M (d+s) (d+t) := by
    have row : Row ((CL (M.take (d+t+1)) (d+s)).map (valuation (M.take (d+t+1))).o) :=
      cl_vals cons hg hl
    rw [hs,List.map_append] at row
    have sub := initial_row row
    obtain ⟨a,ea⟩ := o_psi_sub cons hcl
    rw [sf_ot (hg.ot_v _ hcl)] at ea
    unfold oldArg t2B
    rw [he,List.map_append,List.map_singleton,ea] at sub ⊢
    obtain ⟨tail,e⟩ := row_append (a:=(valuation (M.take (d+t+1))).v (d+s)) sub
    rw [e,sumN_single (tail.1 _ List.mem_cons_self).1]
    exact (psi_le_psi_arg (z_le _)).trans ((le_add_left_self (tail.1 _ List.mem_cons_self).1 _).trans
      (AT0.add_le_step (tail.1 _ List.mem_cons_self).1))
  have non : ¬ Thin M k := by
    intro thin
    have bound := thin.argument H h hh (hg.ot_v _ hcl) (mem_children child).2
      (rank.trans ctx.small) (fun nn ht => ctx.prior nn (ht.trans rank)) lim
    exact bound.not_ge (floor.trans hit.reaches)
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have first : k+1 ∈ children M k := by
    by_contra hn
    exact non ⟨hit.bottom,fun _ h => (hn (first_child h)).elim⟩
  have h₂ : entry M 2 (k+1) ≠ 0 := fun hz => non (thin_of_first H.std hit.bottom hz)
  have h₁ : entry M 1 k < entry M 1 (k+1) := by
    by_contra! le
    have level : Level M k := ⟨hit.bottom,fun _ hc => (child_mid H.std first hc (mem_children hc).1).trans le⟩
    exact h₂ (level.child_zero H.std first)
  have := X.r1s _ _ (mem_children_iff.mp first).2
  have := X.z2 (k+1)
  exact ⟨.inl hit.child,par1_of_child (mem_children_iff.mp child).2 high,hit.bottom,
    first,by omega,by omega,rank⟩

#print axioms LateHit.pivot
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
