import Inverse.VaultReturnToppedPeer

/-! # Agreement at the old slot determines the subscript of the hidden child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace Revealed

theorem right (g : Chain M d j t) (v : Revealed M d j t s c) :
    shk d (j-d) c ∈ children M (j+s) ∧
    entry M 1 (shk d (j-d) c) = entry M 1 (j+s)+1 ∧
    entry M 2 (shk d (j-d) c) = 1 ∧
    shk d (j-d) c ∉ CL (M.take (j+t)) (j+s) := by
  have := g.before
  have := v.old
  have := (mem_children v.child).1
  have sh : shk d (j-d) (d+s) = j+s := by rw [shk,if_pos (by omega)];omega
  have hc := (g.inserted (by omega : d ≤ d+s) v.child v.old).1
  rw [sh] at hc
  refine ⟨hc,?_,?_,?_⟩
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ c)
    rw [show shk d (j-d) (d+u) = j+u by rw [shk,if_pos (by omega)];omega,
      ← (g.same u (by omega)).2.1,← (g.same s (by omega)).2.1,v.rise]
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ c)
    rw [show shk d (j-d) (d+u) = j+u by rw [shk,if_pos (by omega)];omega,
      ← (g.same u (by omega)).2.2,v.top]
  rw [← sh,g.cl (by omega) (by omega)]
  intro hm
  obtain ⟨k,hk,ek⟩ := List.mem_map.mp hm
  have := (mem_children (cl_mem_children hk)).1
  rw [shk,if_pos (by omega),shk,if_pos (by omega)] at ek
  exact v.hidden ((Nat.add_right_cancel ek) ▸ hk)

theorem fresh_rank (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (v : Revealed M d j t s c) (hf : Fresh M d j t s) :
    rk false (shk d (j-d) c) < rk true (j+s) ∧
    (valuation M).v (shk d (j-d) c) = (valuation (M.take (d+t+1))).v c := by
  have g := ctx.window
  have := g.before
  have := g.size
  obtain ⟨r,rfl,f⟩ := v.fence g
  obtain ⟨A,b,he,le,hp⟩ := f.last_path v.hidden
  have eq := Chain.fresh_agree H.std hv g ctx.within hf he
  have := f.limits
  have := v.old
  rw [show shk d (j-d) (d+r+1) = j+(r+1) by rw [shk,if_pos (by omega)];omega,Nat.add_assoc d]
  by_contra hn
  apply ne_of_lt _ eq
  apply f.walk H hv h hh ctx sharp _ he le hp
  intro hr
  apply f.jump_step hv h (by omega : s ≤ r) (by omega) (by omega : s ≤ r+1)
    (hr.trans ctx.small) (by simpa only [← Nat.add_assoc] using f.jump)
  intro small
  have le' : (valuation M).v (j+(r+1)) ≤ (valuation (M.take (d+t+1))).v (d+(r+1)) :=
    ctx.inside false (r+1) (by omega) (small.trans hr)
  exact lt_of_le_of_ne le' (fun e => hn ⟨small.trans hr,e⟩)

theorem counted_smaller (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true)
    (v : Revealed M d j t s c) (hc : shk d (j-d) c ∈ CL M (j+s)) :
    (valuation M).o (shk d (j-d) c) < (valuation (M.take (d+t+1))).o c := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have := v.old
  have := (mem_children v.child).1
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ c)
  rw [show shk d (j-d) (d+u) = j+u by rw [shk,if_pos (by omega)];omega] at hc ⊢
  have cnt : Counted M (j+s) (j+u) := of_decide_eq_true (List.mem_filter.mp hc).2
  have hr := (h.rank _ (by omega : j+s < M.length)).2.1 _ (cl_mem_children hc) cnt.1 cnt.2
  have sub := ctx.desc (by omega : u < t) hr
  obtain ⟨ha,hz,le⟩ := v.leaf g
  by_contra! rev
  exact (sub.tie_or_bad H hv h hh rev).direct H hv h hh sub ha hz le

end Revealed

#print axioms Revealed.fresh_rank
#print axioms Revealed.counted_smaller
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
