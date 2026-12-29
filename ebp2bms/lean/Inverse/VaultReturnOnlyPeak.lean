import Inverse.VaultReturnEarlyPivot

/-! # A single raised-return inequality suffices for the full correspondence -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Early.descend (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (bad : Early M d j t s q) :
    (∃ c k, EarlyHit M d j t s q c k) ∨
    ∃ k u, rk true k < rk true (j+s) ∧
      Stage M p n rk (d+s) k u 0 true ∧ Early M (d+s) k u 0 q := by
  rcases bad.next H hv h hh ctx with hit|⟨k,f,hv',ge⟩
  · exact .inl hit
  right
  have hact := (anc0_of_child bad.branch.child).trans bad.branch.path
  have high := (bad.strict H hv h hh ctx).trans_le ge
  obtain ⟨_,u,len,g⟩ := (ctx.peer_bound H hv h sharp hact f).resolve_left high.not_ge
  have cnt : Counted M (j+s) k := counted_zero f.bottom
  have hr := (h.rank _ ((mem_children f.child).1.trans (mem_children f.child).2)).2.1
    _ f.child cnt.1 cnt.2
  have sub := ctx.recenter g hr
  have cut : d+s+u = d+t := by omega
  refine ⟨k,u,hr,sub,?_⟩
  have late : 1 < u := by have := bad.branch.late;omega
  have high' : entry M 1 (k+0) < entry M 1 (k+0+1) := by
    have link := ctx.window.link ctx.within len g
    rw [Nat.add_zero,← (link 1 late).2.1]
    have e := (link 0 (by omega)).2.1
    simp only [Nat.add_zero] at e
    rw [← e]
    exact bad.branch.high
  refine ⟨⟨⟨late,high',f.bottom,bad.branch.child,?_,bad.branch.rise⟩,bad.branch.top,?_,?_,?_⟩,?_,?_,?_⟩
  · rw [cut];exact bad.branch.path
  · rw [cut];exact bad.branch.old
  · rw [cut];exact bad.branch.hidden
  · rw [cut];exact bad.branch.appears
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

theorem Peaks.no_early (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (no : Peaks M p n rk)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s))) :
    ¬ Early M d j t s q := by
  suffices ∀ r, ∀ {d j t s}, Stage M p n rk d j t s true →
      Sharp M rk (rk true (j+s)) → rk true (j+s) < r → ¬ Early M d j t s q by
    exact this _ ctx sharp (Nat.lt_succ_self _)
  intro r
  induction r with
  | zero => intro _ _ _ _ _ _ lt;omega
  | succ r ih =>
    intro d j t s ctx sharp hl bad
    rcases bad.descend H hv h hh ctx sharp with ⟨c,k,hit⟩|⟨k,u,hr,sub,next⟩
    · exact no.early_hit H hv h hh ctx sharp bad hit
    apply ih sub _ (by rw [Nat.add_zero];omega) next
    intro _ _ _ _ g hs ht
    exact sharp g hs (ht.trans hr)


def PeakCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n → Peaks M p n rk

theorem complete_of_peaks (cases : PeakCases) : Complete := by
  apply complete_of_two_targets
  intro M p H hv ht rk n h hh
  have no := cases M p H hv ht rk n h hh
  refine ⟨no,?_⟩
  intro d j t s ctx sharp c v bad
  by_cases hf : Fresh M d j t s
  · obtain ⟨k,w⟩ := v.fresh_rewrite H hv h hh ctx sharp bad hf
    exact no.rewrite H hv h hh ctx sharp bad v.toRaisedAt v.top w
  exact no.no_early H hv h hh ctx sharp (bad.early H hv ctx v hf)

#print axioms Peaks.no_early
#print axioms complete_of_peaks
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
