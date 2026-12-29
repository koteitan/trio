import Inverse.VaultReturnLastPivot

/-! # When a new counted child follows a strict gain in the old list -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure Overrun (M : Mat) (d j t s : Nat) : Prop where
  child : d+t ∈ children M (d+s)
  top : entry M 2 (d+t) = 1
  counted : d+t ∈ CL (M.take (d+t+1)) (d+s)
  bottom : entry M 2 (j+s) = 0
  rise : entry M 1 (d+t) = entry M 1 (d+s)+1
  equal : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s)
  reaches : beforeLeaf M (d+s) (d+t) ≤ (valuation M).o (j+s)
  last : ∃ A c, CL (M.take (d+t)) (d+s) = A ++ [c] ∧
    (valuation M).o (shk d (j-d) c) < (valuation (M.take (d+t+1))).o c

theorem Overrun.strict (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (b : Overrun M d j t s) :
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


theorem before_counted (hs : standard M) (hv : Prior M)
    (ha : a ∈ children M x) (mem : a ∈ CL (M.take (a+1)) x) (hl : a+1 < M.length) :
    beforeLeaf M x a ≤ (valuation (M.take (a+1))).o x := by
  have ht := Sibling.take (i:=a+1) hs
  have hc := consistent ht.1 ht.2
  have hg := (hv _ hl).1.1
  have hx : x < (M.take (a+1)).length :=
    by have := (mem_children ha).1;rw [List.length_take];omega
  have he := cl_snoc hs hv ha mem
  have row : Row ((CL (M.take (a+1)) x).map (valuation (M.take (a+1))).o) := cl_vals hc hg hx
  rw [he,List.map_append] at row
  unfold beforeLeaf
  rw [o_cl_eq hc hg hx]
  apply psi_le_psi_arg
  rw [he,List.map_append]
  exact ordered_le row (initial_row row) (.inl ⟨_,rfl⟩)

theorem OutputFailure.overrun (H : Data M p) (hv : Prior M)
    (ctx : Stage M p n rk d j t s true)
    (bad : OutputFailure M d j t s) (hc : d+t ∈ children M (d+s))
    (hz : entry M 2 (d+t) = 1) (mem : d+t ∈ CL (M.take (d+t+1)) (d+s)) (hz₀ : entry M 2 (j+s) = 0)
    (mid : entry M 1 (d+t) = entry M 1 (d+s)+1)
    (hf : ¬ Fresh M d j t s) : Overrun M d j t s := by
  have g := ctx.window
  have := g.before
  have := g.size
  have hs := cl_snoc H.std hv hc mem
  refine ⟨hc,hz,mem,hz₀,mid,bad.equal,(before_counted H.std hv hc mem (by omega)).trans ?_,?_⟩
  · exact le_of_not_gt fun lt => bad.failure ⟨lt.le,fun _ _ => lt⟩
  rcases bad.rows with e|need
  · exfalso
    apply hf
    unfold Fresh
    rw [← e]
    exact ⟨(CL (M.take (d+t)) (d+s)).map (valuation (M.take (d+t+1))).o,
      [(valuation (M.take (d+t+1))).o (d+t)],[(valuation (M.take (d+t+1))).o (d+t)],by rw [List.length_map,ctx.window.cl_length ctx.within],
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

#print axioms OutputFailure.overrun
#print axioms Overrun.strict
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
