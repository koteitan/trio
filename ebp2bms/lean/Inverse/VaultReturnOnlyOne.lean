import Inverse.VaultReturnEarlierDescent

/-! # Only a raised child with bottom one remains

The child toward the first difference can be old or new. At bottom
zero a return cannot reach the whole output, nor can a later term
rewrite the previous step. No bound on the number of returns is used.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem beforeLeaf_le (hs : standard M) (hv : Prior M)
    (ha : a ∈ children M x) (hz : entry M 2 a = 0) (hl : a+1 < M.length) :
    beforeLeaf M x a ≤ (valuation (M.take (a+1))).o x := by
  have ht := Sibling.take (i:=a+1) hs
  have hc := consistent ht.1 ht.2
  have hg := (hv _ hl).1.1
  have hx : x < (M.take (a+1)).length :=
    by have := (mem_children ha).1;rw [List.length_take];omega
  have he := cl_snoc hs hv ha (zero_take ha hz (by omega : a < a+1))
  have row : Row ((CL (M.take (a+1)) x).map (valuation (M.take (a+1))).o) := cl_vals hc hg hx
  rw [he,List.map_append] at row
  unfold beforeLeaf
  rw [o_cl_eq hc hg hx]
  apply psi_le_psi_arg
  rw [he,List.map_append]
  exact ordered_le row (initial_row row) (.inl ⟨_,rfl⟩)

theorem OutputFailure.breach (H : Data M p) (hv : Prior M)
    (ctx : Stage M p n rk d j t s true)
    (bad : OutputFailure M d j t s) (hc : d+t ∈ children M (d+s))
    (hz : entry M 2 (d+t) = 0) (hz₀ : entry M 2 (j+s) = 0)
    (mid : entry M 1 (d+t) = entry M 1 (d+s)+1)
    (hf : ¬ Fresh M d j t s) : Breach M d j t s := by
  have g := ctx.window
  have := g.before
  have := g.size
  have hs := cl_snoc H.std hv hc (zero_take hc hz (by omega : d+t < d+t+1))
  refine ⟨hc,hz,hz₀,mid,bad.equal,(beforeLeaf_le H.std hv hc hz (by omega)).trans ?_,?_⟩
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

theorem OutputFailure.one (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (bad : OutputFailure M d j t s) (rise : RaisedAt M d j t s c) : entry M 2 c = 1 := by
  have := (sInvXJ_std H.std.1 H.std.2).1.z2 c
  by_contra hn
  have hz : entry M 2 c = 0 := by omega
  have no (k) (echo : Echo M d j t s k) : False := by
    have f : Immediate M (j+s) k :=
      ⟨cl_mem_children echo.child,echo.same.symm,rise.bottom,echo.zero⟩
    apply echo.reaches.not_gt
    rcases ctx.peer_bound H hv h sharp bad.active f with le|⟨lt,_⟩
    · exact le.trans_lt (ctx.left_strict H hv h hh sharp rise.child rise.path hz)
    exact lt
  rcases lt_or_eq_of_le rise.path.le with lt|eq
  · obtain ⟨k,_,e⟩ := bad.old_zero H hv h hh ctx sharp rise.child rise.path hz lt
    exact no k e
  subst c
  by_cases fresh : Fresh M d j t s
  · obtain ⟨k,_,e⟩ := bad.new_zero H hv h hh ctx sharp rise.child hz fresh
    exact no k e
  exact no_breach H hv h hh ctx sharp (bad.breach H hv ctx rise.child hz rise.bottom rise.rise fresh)

def OneCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ d j t s, Stage M p n rk d j t s true → Sharp M rk (rk true (j+s)) →
    ∀ c, RaisedAt M d j t s c → entry M 2 c = 1 → ¬ OutputFailure M d j t s

theorem complete_of_one (cases : OneCases) : Complete := by
  apply complete_of_raised
  intro M p H hv ht rk n h hh d j t s ctx sharp hz c hc path mid bad
  obtain ⟨late,high⟩ := bad.late H hv h hh ctx sharp
  have rise : RaisedAt M d j t s c := ⟨late,high,hz,hc,path,mid⟩
  exact cases M p H hv ht rk n h hh d j t s ctx sharp c rise
    (bad.one H hv h hh ctx sharp rise) bad

#print axioms OutputFailure.one
#print axioms complete_of_one
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
