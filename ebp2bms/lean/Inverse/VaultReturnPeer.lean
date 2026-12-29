import Inverse.VaultReturnLevelReturn

/-! # A same-level return must itself start with a rise -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure Peer (M : Mat) (d j t s c k : Nat) : Prop where
  after : j+t ≤ k
  child : k ∈ CL M (j+s)
  same : entry M 1 k = entry M 1 (j+s)
  zero : entry M 2 k = 0
  index : (valuation M).v k = (valuation M).v (j+s)
  branch : CL M k ≠ []
  reaches : (valuation (M.take (d+t+1))).o (d+s) ≤ (valuation M).o k ∨
    c = d+t ∧ EarlierStep M d j t s k

theorem Peer.rise (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (bad : OutputFailure M d j t s)
    (peer : Peer M d j t s c k)
    (hc : c ∈ CL (M.take (d+t+1)) (d+s)) (he : entry M 1 (d+s) < entry M 1 c) :
    entry M 1 (k+1) = entry M 1 k+1 := by
  have := ctx.window.before
  have := ctx.window.size
  have := ctx.within
  have hs := Sibling.take (i:=d+t+1) H.std
  have cons := consistent hs.1 hs.2
  have valid := (hv _ (by omega : d+t+1 < M.length)).1.1
  have size : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have hk := peer.child
  have hm := cl_mem_children hk
  have hl := (mem_children hm).2
  have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp hk).2
  have hr := (h.rank _ ((mem_children hm).1.trans hl)).2.1 _ hm cnt.1 cnt.2
  have prev : Before M p rk (rk true k) := fun nn h => ctx.prior nn (h.trans hr)
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ peer.branch
  have hf := first_child (cl_mem_children ha)
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have := X.r1s _ _ (mem_children_iff.mp hf).2
  by_contra hn
  have lev : Level M k := ⟨peer.zero,fun _ hx =>
    (child_mid H.std hf hx (mem_children hx).1).trans (by omega)⟩
  have ho := (output h hh hl (hr.trans ctx.small)).1
  rcases peer.reaches with ge|⟨_,P,w,b,y,_,left,eq,gt,_,big⟩
  · have hmc := cl_mem_children hc
    have hc' := (mem_children hmc).2
    have hcl := hc'
    rw [List.length_take] at hcl
    have hpar := par1_of_child (mem_children_iff.mp hmc).2 (by
      rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];exact he)
    have high := v_par1_lt cons valid (Classical.choose_spec (rk_std hs.1 hs.2))
      _ c (d+s) le_rfl hc' (by rw [entry_take M 1 (by omega : c < d+t+1)];omega) hpar
    have lim := lev.argument H h hh (valid.ot_v _ hc') hl (hr.trans ctx.small) prev
      ((peer.index.trans bad.equal).trans_lt high)
    have floor := counted_floor cons valid hc
    apply ge.not_gt
    rw [ho,o_cl_eq cons valid size]
    exact psi_lt_psi_z_iff.mpr (.inr ⟨peer.index.trans bad.equal,lim.trans_le floor⟩)
  rw [eq] at ho
  have row : Row (kids (M.take (d+t+1)) (d+s)) := cl_vals cons valid size
  rw [left] at row
  have hot : isOT (psi w b z) = true :=
    (row.1 _ (List.mem_append_right _ List.mem_cons_self)).1
  have lim := lev.argument H h hh (isOT_sub hot) hl (hr.trans ctx.small) prev (peer.index.trans_lt gt)
  have ceil : y < Om w := (psi.inj ho).2.1.trans_lt lim
  apply ceil.not_ge
  apply le_trans _ big
  exact ((psi_le_psi_arg (z_le _)).trans (le_add_left_self hot _)).trans
    (AT0.add_le_step hot)


structure RaisedAt (M : Mat) (d j t s c : Nat) : Prop where
  late : s+1 < t
  high : entry M 1 (j+s) < entry M 1 (j+s+1)
  bottom : entry M 2 (j+s) = 0
  child : c ∈ children M (d+s)
  path : Anc0 M c (d+t)
  rise : entry M 1 c = entry M 1 (d+s)+1

def Remaining := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ d j t s, Stage M p n rk d j t s true → Sharp M rk (rk true (j+s)) →
    OutputFailure M d j t s → ∀ c, RaisedAt M d j t s c →
      (entry M 2 c = 1 → False) ∧
      (entry M 2 c = 0 → ∀ k, Peer M d j t s c k → entry M 1 (k+1) = entry M 1 k+1 → False)

theorem complete_of_peers (cases : Remaining) : Complete := by
  apply complete_of_raised
  intro M p H hv ht rk n h hh d j t s ctx sharp hz c hc path he bad
  obtain ⟨late,high⟩ := bad.late H hv h hh ctx sharp
  obtain ⟨one,zero⟩ := cases M p H hv ht rk n h hh d j t s ctx sharp bad c
    ⟨late,high,hz,hc,path,he⟩
  have := (sInvXJ_std H.std.1 H.std.2).1.z2 c
  have hzero : entry M 2 c = 0 := by by_contra hn;exact one (by omega)
  obtain ⟨k,peer⟩ : ∃ k, Peer M d j t s c k := by
    obtain ⟨k,hk,hm,em,ez,ev,hn,ge⟩ := bad.zero_return H hv h hh ctx sharp hc path hzero
    exact ⟨k,hk,hm,em,ez,ev,hn,ge⟩
  exact zero hzero k peer (peer.rise H hv h hh ctx bad
    (zero_take hc hzero (Nat.lt_succ_of_le path.le)) (by omega))

theorem Peer.immediate (zero : entry M 2 (j+s) = 0) (peer : Peer M d j t s c k) :
    Immediate M (j+s) k := ⟨cl_mem_children peer.child,peer.same.symm,zero,peer.zero⟩

#print axioms Peer.rise
#print axioms complete_of_peers
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
