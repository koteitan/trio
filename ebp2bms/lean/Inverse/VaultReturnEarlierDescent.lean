import Inverse.VaultReturnEarlierChild

/-! # Descending through same-level children

The later child must match the entire old part. Its output at the
last old position is no greater than the parent's output there.
This reproduces the obstruction at strictly smaller evaluation rank.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Stage.recenter (ctx : Stage M p n rk d j t s true) (win : Chain M i k u)
    (hr : rk true k < rk true (j+s)) : Stage M p n rk i k u 0 true := by
  refine ⟨win,win.pos,hr.trans ctx.small,?_,?_⟩
  · intro _ _ _ nn h
    exact ctx.prior nn (h.trans hr)
  intro _ _ _ g b a ha h
  exact ctx.lower g b a ha (h.trans hr)

theorem Breach.descend (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (bad : Breach M d j t s) :
    ∃ k u, rk true k < rk true (j+s) ∧
      Stage M p n rk (d+s) k u 0 true ∧ Breach M (d+s) k u 0 := by
  obtain ⟨k,f,hv',ge⟩ := bad.next H hv h hh ctx
  have hact := anc0_of_child bad.child
  have high := (bad.strict H hv h hh ctx).trans_le ge
  obtain ⟨_,u,len,g⟩ := (ctx.peer_bound H hv h sharp hact f).resolve_left high.not_ge
  have cnt : Counted M (j+s) k := counted_zero f.bottom
  have hr := (h.rank _ ((mem_children f.child).1.trans (mem_children f.child).2)).2.1
    _ f.child cnt.1 cnt.2
  have sub := ctx.recenter g hr
  have cut : d+s+u = d+t := by omega
  refine ⟨k,u,hr,sub,?_⟩
  constructor
  · rw [cut];exact bad.child
  · rw [cut];exact bad.zero
  · exact f.bottom
  · rw [cut];exact bad.rise
  · rw [cut];exact hv'.trans bad.equal
  · rw [cut];exact ge
  obtain ⟨A,c,he,lt⟩ := bad.last
  have he' : CL (M.take (d+s+u)) (d+s+0) = A ++ [c] := by rw [cut,Nat.add_zero,he]
  refine ⟨A,c,he',?_⟩
  rw [cut]
  apply lt_of_le_of_lt _ lt
  obtain ⟨_,hry⟩ := ctx.slot hv h he
  obtain ⟨hm,hrk⟩ := sub.slot hv h he'
  have hl := (mem_children (cl_mem_children hm)).2
  have hc : c ∈ CL (M.take (d+t)) (d+s) := by simp [he]
  obtain ⟨hx,hc'⟩ := mem_children (cl_mem_children hc)
  rw [List.length_take] at hc'
  have := g.before
  have := ctx.window.before
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hx.le
  rw [show shk (d+s) (k-(d+s)) (d+s+a) = k+a by rw [shk,if_pos (by omega)];omega] at hrk hl ⊢
  rw [show shk d (j-d) (d+s+a) = j+s+a by rw [shk,if_pos (by omega)];omega] at hry ⊢
  exact f.slot_le H hv h hh ctx.lower (ctx.window.link ctx.within len g) (by omega) hl
    (hrk.trans hr) (hry.trans ctx.small)

theorem no_breach (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s))) :
    ¬ Breach M d j t s := by
  suffices ∀ r, ∀ {d j t s}, Stage M p n rk d j t s true →
      Sharp M rk (rk true (j+s)) → rk true (j+s) < r → ¬ Breach M d j t s by
    exact this _ ctx sharp (Nat.lt_succ_self _)
  intro r
  induction r with
  | zero => intro _ _ _ _ _ _ lt;omega
  | succ r ih =>
    intro d j t s ctx sharp hl bad
    obtain ⟨k,u,hr,sub,next⟩ := bad.descend H hv h hh ctx sharp
    apply ih sub _ (by rw [Nat.add_zero];omega) next
    intro _ _ _ _ g hs ht
    exact sharp g hs (ht.trans hr)

#print axioms no_breach
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
