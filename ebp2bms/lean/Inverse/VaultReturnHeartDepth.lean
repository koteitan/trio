import Inverse.VaultReturnSealedCalls

/-! # A forward reference lies strictly below the translated depth at a heart gap -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



set_option maxHeartbeats 700000 in
theorem HeartGap.anchor_lt (hs : standard M) (gap : HeartGap M x a r u)
    (before : x < a) (path : Anc0 M x (x+u)) (hy : y+1 = a+u)
    (hc : Anchor M y m c) :
    entry M 0 c < entry M 0 (x+u) + (entry M 0 a - entry M 0 x) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have size := gap.size
  have hcy := hc.earlier
  have drop := gap.drop
  rw [← hy,← hc.eq,entry_col M c,heartCol] at drop
  simp only [TRIO.collt] at drop
  have pos : 0 < u := by
    by_contra! h
    obtain rfl : u = 0 := by omega
    have := gap.pos
    omega
  have dep := anc0_e0_lt path (by omega)
  by_cases ca : c ≤ a
  · rcases ca.lt_or_eq with lt|rfl
    · have := anc0_e0_lt (anc_between hc.above a lt.le (by omega)) lt.ne
      omega
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ c by omega)
  have ku : k < u := by omega
  have d := gap.same.depth ku
  have mid := gap.same.middle ku
  have bot : entry M 2 (a+k) = entry M 2 (x+k) := e2_of_col (gap.same k ku)
  by_contra! bad
  have eq : entry M 0 (x+u) = entry M 0 (x+k) := by omega
  obtain ⟨b,hb⟩ := par0_some_of (M:=M) (by omega : 0 < x+k) (by rw [X.e00];omega)
  obtain ⟨h₁,h₂,w⟩ := (par0_spec M).mp hb
  have hp : par M 0 (x+u) = some b := by
    refine (par0_spec M).mpr ⟨by omega,by omega,?_⟩
    intro v hv hv'
    rcases lt_trichotomy v (x+k) with h|h|h
    · have := w v hv h;omega
    · rw [h,eq]
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ v)
    have := gap.same.depth (by omega : q < u)
    have := anc0_interval hc.above (a+q) (by omega) (by omega)
    omega
  have le := AQS.sib_colLe X.loc.1
    (mem_children_iff.mpr ⟨by omega,hb⟩) (mem_children_iff.mpr ⟨by omega,hp⟩) (by omega)
  rw [entry_col M (x+u),entry_col M (x+k)] at le
  simp only [colLe] at le
  have guard : TRIO.le1 M x (x+u) → TRIO.le1 M x (x+k) := by
    intro g
    have win := (le1_window g.2.1 path).mp g
    have pk := anc_between path (x+k) (by omega) (by omega)
    apply (le1_window (by omega) pk).mpr
    intro e he h ne
    by_cases h' : e = x+k
    · subst e
      have := win _ path (.refl _) (by omega)
      omega
    exact win _ he ((anc0_par h h' hb).trans (anc0_of_par M 0 _ _ hp)) ne
  split at drop
  · rename_i gd
    rw [if_pos (guard gd)] at mid
    omega
  split at mid <;> omega



variable {l : Nat}

theorem ClosedSpan.seal (hs : standard M) (f : ClosedSpan M rk x b a u l)
    (gap : HeartGap M x a r u) (before : x < a) (path : Anc0 M x (x+u)) :
    Sealed.Chain M (x+l) (a+l) (u-l) := by
  have := f.old
  have := gap.size
  have := f.late
  have ze := f.zero
  have zl : entry M 2 (x+l) = 0 := (f.same 0 (by omega)).2.2.trans ze
  have off : entry M 0 (a+l) - entry M 0 (x+l) = entry M 0 a - entry M 0 x := by
    rw [gap.same.depth f.old];omega
  refine ⟨⟨by omega,by omega,by omega,f.same⟩,f.sync,?_,f.guard,f.trace,?_,?_⟩
  · refine ⟨⟨by rw [List.length_take];omega,by rw [entry_take M 2 (by omega),ze],?_⟩,
        ⟨by rw [List.length_take];omega,by rw [entry_take M 2 (by omega),zl],?_⟩,?_,?_,?_⟩
    · intro j hj
      rw [Nat.add_assoc a l j]
      exact anc0_to_take (f.paths gap (by omega) (by omega : l+j < u)).2 (by omega)
    · intro j hj
      rw [Nat.add_assoc x l j]
      exact anc0_to_take (f.paths gap (by omega) (by omega : l+j < u)).1 (by omega)
    · intro j hj
      rw [entry_take M 0 (by omega),entry_take M 0 (by omega),
        entry_take M 0 (by omega),entry_take M 0 (by omega)]
      exact (f.same j hj).1.symm
    · intro j hj
      rw [entry_take M 1 (by omega),entry_take M 1 (by omega)]
      exact (f.same j hj).2.1.symm
    · intro j hj
      rw [entry_take M 2 (by omega),entry_take M 2 (by omega)]
      exact (f.same j hj).2.2.symm
  · rw [show a+l+(u-l) = a+u by omega,show x+l+(u-l) = x+u by omega,off]
    have drop := gap.drop
    rw [entry_col M (a+u),heartCol] at drop
    simp only [TRIO.collt] at drop
    omega
  intro y m c hy hc
  rw [show x+l+(u-l) = x+u by omega,off]
  exact gap.anchor_lt hs before path (by omega) hc

theorem ClosedSpan.equal (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n)
    (f : ClosedSpan M rk x b a u l) (gap : HeartGap M x a r u)
    (before : x < a) (path : Anc0 M x (x+u))
    (len : x+u < b) (size : b < M.length)
    (small : rk true a ≤ rk true n) (prev : Before M p rk (rk true a)) :
    (valuation (M.take b)).o (x+l) = (valuation M).o (a+l) ∧
    (valuation (M.take (x+u+1))).o (x+l) = (valuation M).o (a+l) := by
  have g := f.seal H.std gap before path
  have := f.old
  have bound := Sealed.compare H hv h hh g (by
    rw [show a+l+(u-l) = a+u by omega];exact f.stopped) small prev true 0 g.pos f.smaller
  change (valuation M).o (a+l) ≤ (valuation (M.take (x+l+(u-l)+1))).o (x+l) at bound
  rw [show x+l+(u-l) = x+u by omega] at bound
  have le := prior_le H.std hv (by omega : x+l < x+u+1) len size
  exact ⟨f.rev.antisymm (bound.trans le),(le.trans f.rev).antisymm bound⟩

#print axioms HeartGap.anchor_lt
#print axioms ClosedSpan.equal
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
