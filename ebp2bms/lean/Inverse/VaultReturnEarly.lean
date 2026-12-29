import Inverse.VaultReturnRevealFresh

/-! # A change at the old last child before a previously hidden child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure Early (M : Mat) (d j t s q : Nat) : Prop where
  branch : Revealed M d j t s q
  equal : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s)
  reaches : beforeLeaf M (d+s) (d+t) ≤ (valuation M).o (j+s)
  last : ∃ A c, CL (M.take (d+t)) (d+s) = A ++ [c] ∧
    (valuation M).o (shk d (j-d) c) < (valuation (M.take (d+t+1))).o c

theorem Early.strict (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (b : Early M d j t s q) :
    (valuation (M.take (d+t))).o (d+s) < beforeLeaf M (d+s) (d+t) := by
  have g := ctx.window
  have := g.before
  have := g.size
  obtain ⟨A,c,he,lt⟩ := b.last
  have hc : c ∈ CL (M.take (d+t)) (d+s) := by simp [he]
  obtain ⟨hxc,hl⟩ := mem_children (cl_mem_children hc)
  rw [List.length_take] at hl
  have hr := (ctx.slot hv h he).2.trans ctx.small
  have gt := (g.old_le H hv h hh (by omega) (by omega : c < d+t) hr).trans_lt lt
  have ht : (M.take (d+t+1)).take (d+t) = M.take (d+t) :=
    by rw [List.take_take,min_eq_left (by omega)]
  have data : Data (M.take (d+t+1)) (d+t) :=
    ⟨Sibling.take H.std,by rw [List.length_take];omega,by rw [ht];exact (hv _ (by omega)).1.1⟩
  unfold beforeLeaf
  rw [← ht]
  exact strict_before data (hv _ (by omega)).1.1 (by rw [ht,he] : _ = A ++ [c]) (by rw [ht];exact gt)



theorem Revealed.leftward (v : Revealed M d j t s q) (hc : c ∈ CL (M.take (d+t)) (d+s)) :
    c < q := by
  have ch := cl_mem_children hc
  have := (mem_children ch).2
  rw [List.length_take] at this
  rw [children_take,List.mem_filter] at ch
  by_contra! le
  exact not_anc_sib v.child ch.1 (by intro e;subst q;exact v.hidden hc)
    (anc_between v.path c le (by omega))

theorem OutputFailure.early (H : Data M p) (hv : Prior M)
    (ctx : Stage M p n rk d j t s true)
    (bad : OutputFailure M d j t s) (v : Revealed M d j t s q)
    (hf : ¬ Fresh M d j t s) : Early M d j t s q := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have hs := v.appears_last g hv
  refine ⟨v,bad.equal,?_,?_⟩
  · have ht := Sibling.take (i:=d+t+1) H.std
    have hc := consistent ht.1 ht.2
    have hg := (hv _ (by omega : d+t+1 < M.length)).1.1
    have hx : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
    have row : Row ((CL (M.take (d+t+1)) (d+s)).map (valuation (M.take (d+t+1))).o) :=
      cl_vals hc hg hx
    rw [hs,List.map_append] at row
    apply le_trans _ (show (valuation (M.take (d+t+1))).o (d+s) ≤ (valuation M).o (j+s)
      from le_of_not_gt fun lt => bad.failure ⟨lt.le,fun _ _ => lt⟩)
    unfold beforeLeaf
    rw [o_cl_eq hc hg hx]
    apply psi_le_psi_arg
    rw [hs,List.map_append]
    exact ordered_le row (initial_row row) (.inl ⟨_,rfl⟩)
  rcases bad.rows with e|need
  · exfalso
    apply hf
    unfold Fresh
    rw [← e]
    exact ⟨(CL (M.take (d+t)) (d+s)).map (valuation (M.take (d+t+1))).o,
      [(valuation (M.take (d+t+1))).o q],[(valuation (M.take (d+t+1))).o q],by rw [List.length_map,ctx.window.cl_length ctx.within],
      by rw [Divergence.kids,hs,List.map_append,List.map_singleton],
      by rw [Divergence.kids,hs,List.map_append,List.map_singleton],List.cons_ne_nil _ _⟩
  cases need with
  | fresh P l r x sz hL hR => exact (hf ⟨P,l,x::r,sz,hL,hR,List.cons_ne_nil _ _⟩).elim
  | rewrite P l r x w b a y sz hL hR gt _ _ _ _ _ =>
    rw [g.cl_length ctx.within] at sz
    rcases nil_or_snoc (CL (M.take (d+t)) (d+s)) with he|⟨A,c,he⟩
    · simp [he] at sz
    have hc : c ∈ CL (M.take (d+t)) (d+s) := by simp [he]
    obtain ⟨hxc,hcl⟩ := mem_children (cl_mem_children hc)
    rw [List.length_take] at hcl
    obtain ⟨L,R,left,right,_⟩ := Chain.align_kids H.std hv g ctx.within he
    unfold Divergence.kids at hL hR
    rw [left] at hL
    rw [right] at hR
    simp only [he,List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at sz
    have eqL := (at_place hL sz).1
    have eqR := (at_place hR (by rw [List.length_map,sz])).1
    exact ⟨A,c,he,by rw [eqL,eqR];exact gt⟩

#print axioms OutputFailure.early
#print axioms Early.strict
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
