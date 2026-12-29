import Inverse.VaultReturnPathGain

/-! # A raised child missing from the extended list leaves the old list in place -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem RaisedAt.fixed (g : Chain M d j t) (hv : Prior M) (rise : RaisedAt M d j t s c)
    (hn : c ∉ CL (M.take (d+t+1)) (d+s)) :
    CL (M.take (d+t+1)) (d+s) = CL (M.take (d+t)) (d+s) := by
  have := g.before
  have := g.size
  have := rise.path.le
  have hl : d+t < M.length := by omega
  have ht : Prior (M.take (d+t+1)) := by
    intro b hb
    rw [List.length_take] at hb
    rw [List.take_take,min_eq_left (by omega)]
    exact hv _ (by omega)
  obtain ⟨L,left⟩ := cl_extend (Sibling.take g.std) ht
    (by rw [List.length_take];omega : d+t ≤ (M.take (d+t+1)).length) (d+s)
  rw [List.take_take,min_eq_left (by omega)] at left
  suffices L = [] by rw [left,this,List.append_nil]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro k hk
  have mem : k ∈ CL (M.take (d+t+1)) (d+s) := by rw [left];exact List.mem_append_right _ hk
  have lt : k < c := by
    have child := cl_mem_children mem
    have := (mem_children child).2
    rw [List.length_take] at this
    rw [children_take,List.mem_filter] at child
    by_contra! le
    exact not_anc_sib rise.child child.1 (by intro e;subst k;contradiction)
      (anc_between rise.path k le (by omega))
  have prev := cl_earlier (show c ∈ children (M.take (d+t+1)) (d+s) by
    rw [children_take,List.mem_filter];exact ⟨rise.child,decide_eq_true (by omega)⟩) mem lt
  rw [List.take_take,min_eq_left (by omega)] at prev
  have hp : Prior (M.take (d+t)) := by
    intro b hb
    rw [List.length_take] at hb
    rw [List.take_take,min_eq_left (by omega)]
    exact hv _ (by omega)
  obtain ⟨R,right⟩ := cl_extend (Sibling.take g.std) hp
    (by rw [List.length_take];omega : c ≤ (M.take (d+t)).length) (d+s)
  rw [List.take_take,min_eq_left (by omega)] at right
  have order := cl_sorted (M.take (d+t+1)) (d+s)
  rw [left,right] at order
  exact (lt_irrefl k) ((List.pairwise_append.mp order).2.2 _ (List.mem_append_left _ prev) _ hk)

theorem RaisedAt.before_high (hs : standard M) (rise : RaisedAt M d j t s c)
    (hz : entry M 2 c = 1) (hb : b ∈ CL (M.take a) (d+s)) (hle : b ≤ c) :
    entry M 1 b = entry M 1 (d+s)+1 ∧ entry M 2 b = 1 := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have child := cl_mem_children hb
  rw [children_take,List.mem_filter] at child
  have hp := (mem_children_iff.mp child.1).2
  have := X.r0p _ _ hp
  have := X.r0p _ _ (mem_children_iff.mp rise.child).2
  have := X.r1s _ _ hp
  have := X.z2 b
  have := rise.rise
  have le := AQS.sib_colLe X.loc.1 child.1 rise.child hle
  rw [entry_col M b,entry_col M c] at le
  simp only [colLe] at le
  omega

theorem OutputFailure.unseen_gain (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (bad : OutputFailure M d j t s) (rise : RaisedAt M d j t s c)
    (hn : c ∉ CL (M.take (d+t+1)) (d+s)) :
    ∃ A b, CL (M.take (d+t)) (d+s) = A ++ [b] ∧ b < c ∧
      (valuation M).o (shk d (j-d) b) < (valuation (M.take (d+t+1))).o b := by
  have := rise.path.le
  have := (mem_children rise.child).1
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ c-1)
  obtain rfl : c = d+r+1 := by omega
  obtain ⟨jump,top⟩ := rise.unseen H.std (by omega) hn
  have f : Fence M d j t s r := ⟨ctx.window,rise,by simpa using jump⟩
  rw [rise.fixed ctx.window hv hn] at hn
  obtain ⟨A,b,he,lt,gt⟩ := f.gain H hv h hh ctx sharp bad hn top
  exact ⟨A,b,he,by omega,gt⟩

#print axioms OutputFailure.unseen_gain
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
