import Inverse.VaultReturnUnseen

/-! # A rewrite past a changed last child, including an indirect change -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem OutputFailure.stable_last (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (bad : OutputFailure M d j t s) (hz : entry M 2 (j+s) = 0)
    {A : List Nat} (he : CL (M.take (d+t)) (d+s) = A ++ [c])
    (fixed : CL (M.take (d+t+1)) (d+s) = CL (M.take (d+t)) (d+s))
    (gt : (valuation M).o (shk d (j-d) c) < (valuation (M.take (d+t+1))).o c) :
    ∃ k, shk d (j-d) c ≤ k ∧ RaisedRewrite M d j t s c k := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have hc : c ∈ CL (M.take (d+t)) (d+s) := by simp [he]
  have hcl' : c ∈ CL (M.take (d+t+1)) (d+s) := by rwa [fixed]
  obtain ⟨hx,hl⟩ := mem_children (cl_mem_children hc)
  rw [List.length_take] at hl
  have hr := (ctx.slot hv h he).2
  have grow : (valuation (M.take (d+t))).o (d+s) < (valuation (M.take (d+t+1))).o (d+s) := by
    have ht : (M.take (d+t+1)).take (d+t) = M.take (d+t) :=
      by rw [List.take_take,min_eq_left (by omega)]
    have data : Data (M.take (d+t+1)) (d+t) :=
      ⟨Sibling.take H.std,by rw [List.length_take];omega,by rw [ht];exact (hv _ (by omega)).1.1⟩
    rw [← ht]
    apply strict_last data (hv _ (by omega)).1.1 (by rw [ht,he] : _ = A ++ [c])
    rw [ht]
    exact (g.old_le H hv h hh (by omega) (by omega : c < d+t) (hr.trans ctx.small)).trans_lt gt
  obtain ⟨L,R,left,right,common,_⟩ := Chain.align_kids H.std hv g ctx.within he
  have eq := fixed.trans he
  rw [left] at eq
  have e : L = [] := (List.cons.inj (List.append_cancel_left eq)).2
  subst L
  have mem (k) (hk : k ∈ shk d (j-d) c::R) : k ∈ CL M (j+s) := by
    rw [right]
    exact List.mem_append_right _ hk
  have lt (k) (hk : k ∈ shk d (j-d) c::R) :
      (valuation M).o k < (valuation (M.take (d+t+1))).o c := by
    rcases List.mem_cons.mp hk with rfl|hk
    · exact gt
    have dec := hh _ (by omega : j+s < M.length) ctx.small
    change ((CL M (j+s)).map (valuation M).o).Pairwise _ at dec
    rw [right,List.map_append,List.map_cons] at dec
    exact ((List.pairwise_cons.mp (List.pairwise_append.mp dec).2.1).1 _
      (List.mem_map_of_mem hk)).trans_lt gt
  apply bad.last_rewrite H hv h hh ctx sharp hz grow hcl'
    (P:=A.map (valuation (M.take (d+t+1))).o)
    (R:=(shk d (j-d) c :: R).map (valuation M).o)
    (by rw [Divergence.kids,left,List.map_append,List.map_singleton])
    (by rw [Divergence.kids,right,List.map_append,common])
  · intro e hm
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
    exact lt k hk
  intro e hm
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
  refine ⟨k,mem k hk,?_,rfl⟩
  rcases List.mem_cons.mp hk with rfl|hk
  · exact le_rfl
  have order := cl_sorted M (j+s)
  rw [right] at order
  exact ((List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1 _ hk).le

structure LastRewrite (M : Mat) (d j t s c b k : Nat) : Prop extends RaisedRewrite M d j t s b k where
  last : ∃ A, CL (M.take (d+t+1)) (d+s) = A ++ [b]
  le : b ≤ c
  middle : entry M 1 b = entry M 1 (d+s)+1
  top : entry M 2 b = 1
  later : shk d (j-d) b ≤ k

theorem OutputFailure.fixed_rewrite (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (bad : OutputFailure M d j t s) (rise : RaisedAt M d j t s c) (hz : entry M 2 c = 1)
    (hn : c ∉ CL (M.take (d+t+1)) (d+s) ∨ c ∈ CL (M.take (d+t)) (d+s)) :
    ∃ b k, LastRewrite M d j t s c b k := by
  rcases hn with hn|hc
  · obtain ⟨A,b,he,lt,gt⟩ := bad.unseen_gain H hv h hh ctx sharp rise hn
    have fixed := rise.fixed ctx.window hv hn
    obtain ⟨k,hk,w⟩ := bad.stable_last H hv h hh ctx sharp rise.bottom he fixed gt
    obtain ⟨mid,top⟩ := rise.before_high H.std hz (by simp [he] : b ∈ CL (M.take (d+t)) (d+s)) lt.le
    exact ⟨b,k,w,⟨A,fixed.trans he⟩,lt.le,mid,top,hk⟩
  obtain ⟨k,hk,w⟩ := bad.old_counted H hv h hh ctx sharp rise hc
  obtain ⟨A,he⟩ := last_on_path hc rise.path
  obtain ⟨_,_,left,_⟩ := Chain.align_kids H.std hv ctx.window ctx.within he
  have := ctx.window.before
  have := ctx.window.size
  refine ⟨c,k,w,?_,le_rfl,rise.rise,hz,hk⟩
  obtain ⟨P,B,hB⟩ := List.append_of_mem (show c ∈ CL (M.take (d+t+1)) (d+s) by simp [left])
  have em : B = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    have mem : a ∈ CL (M.take (d+t+1)) (d+s) := by simp [hB,ha]
    have ch := cl_mem_children mem
    rw [children_take,List.mem_filter] at ch
    have hle : a < d+t+1 := of_decide_eq_true ch.2
    have lt := (sib_order (cl_sorted _ _) hB).2 a ha
    exact not_anc_sib rise.child ch.1 lt.ne (anc_between rise.path _ lt.le (by omega))
  exact ⟨P,by rw [hB,em]⟩

#print axioms OutputFailure.fixed_rewrite
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
