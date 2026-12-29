import Inverse.VaultReturnBalanceWeight

/-! # Upgrade bounds at either of the two remaining depths -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L P : List T} {w E : T} {l z' : Nat}
theorem ClosedSpan.shallow_le {B : List T}
    (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n)
    (last : LastRise M rk y B i k a L P w)
    (v : FinalReplay M x y b i a r u P)
    (gap : HeartGap M x a (r+1) u) (depth : entry M 0 (a+u) ≤ entry M 0 a + 2)
    (closed : ClosedSpan M rk x b a u l)
    (sub : rk true (i+l) < rk true n) (sm : rk true a < rk true n) (prev : Before M p rk (rk true a)) :
    (valuation M).o (a+l) ≤ (valuation M).o (i+l) := by
  have := last.heart.before
  have := gap.size
  have := v.finish.before
  have := v.long
  have := closed.late
  have := closed.old
  have low : entry M 1 (i+l) ≤ entry M 1 i := by
    have ng := unguarded (by omega : x < x+l) closed.low (.refl _)
    have e := v.start.middle closed.old
    rw [if_neg ng] at e
    have := v.start.base (by omega) (by omega)
    have := closed.low
    omega
  have f : LowCopy M i a u l := ⟨closed.late,closed.old,closed.path,low,closed.zero⟩
  have path : Anc0 M i (i+u) := path_of_depth (by omega) (last.heart.deep_left last.heart.before v.link)
  have maps (q) (hq : 1 < q) (le : q ≤ u) :
      BranchStep M i a q ((valuation M).v i) ((valuation M).v a) := by
    have heart := last.heart
    have link := v.link
    obtain ⟨z',rfl⟩ := Nat.exists_eq_add_of_le heart.before.le
    exact heart.branchStep H.std hv h ((h.rank _ last.size).1.trans sm) (by decide)
      (fun _ h' => link _ (by omega)) (by omega) hq
  obtain ⟨_,z',ze,map⟩ := maps _ v.long le_rfl
  rw [show z' = a-i by omega] at map
  have ch : Chase M rk i L a (P ++ [w]) := .move .start last.toVisit
  have guard : StrictTransfer M (i+l) (a+l) (u-l) := f.transfer H.std hv v.link last.heart.before path gap.size (fun _ g => ch.guard_from g) map
  have trace : Traceable M (i+l) (a+l) (u-l) := f.trace H.std hv last.toVisit last.heart gap.size v.link map
  have sync := f.synced v.link (by omega) maps
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hd := anc0_e0_lt path (by omega)
  obtain ⟨t,fit⟩ := last.next.fit H.std
  have dep := (fit.next_col (fit.maximal v.link gap.size.le) gap.size).1
  have sealed' := f.seal v.link last.heart.before gap.size sync guard trace dep (by
    intro e m c he hc
    have ha : Anc0 M a e := by
      rw [show e = a+u-1 by omega]
      exact v.target.path
    have eq : entry M 0 c = entry M 0 (e+1) := e0_of_col hc.eq
    rw [he] at eq
    have shape : entry M 0 c = entry M 0 m + 1 := e0_of_col hc.shape
    by_contra! bad
    have ma : Anc0 M a m := by
      rcases anc0_total (anc0_of_par M 1 _ _ hc.par) ha with p|p
      · by_cases me : m = a
        · subst m;exact .refl _
        have := anc0_e0_lt p me;omega
      exact p
    by_cases me : m = a
    · subst m
      have ng := unguarded (by omega : i < i+l) f.low
        (f.paths v.link (by omega : l ≤ u-1) (by omega)).1
      have low' := mt (v.link.guarded (by omega : u-1 < u) (by omega) (by omega)).mpr ng
      rw [show a+(u-1) = e by omega] at low'
      exact low' (le1_par1_up (le1_self (by omega)) hc.par (by omega))
    have := par_lt _ _ _ _ hc.par
    obtain ⟨j,hj,pa⟩ := child_toward ma (Ne.symm me) (by omega)
    have := X.r0p _ _ (mem_children_iff.mp hj).2
    have jm : j = m := by
      by_contra ne
      have := anc0_e0_lt pa ne;omega
    subst j
    have := (v.target.high _ hj (by omega)).2
    have bot : entry M 2 c = entry M 2 m + 1 := e2_of_col hc.shape
    have := X.z2 c
    omega)
  have paid := Sealed.compare H hv h hh sealed' (by
    rw [show a+l+(u-l) = a+u by omega];exact closed.stopped) sm.le prev true 0 sealed'.pos closed.smaller
  change (valuation M).o (a+l) ≤ (valuation (M.take (i+l+(u-l)+1))).o (i+l) at paid
  rw [show i+l+(u-l) = i+u by omega] at paid
  exact paid.trans (by
    rcases lt_or_eq_of_le (by omega : i+u+1 ≤ M.length) with lt|eq
    · have := H.len
      exact (prior_le H.std hv (by omega) (by omega : i+u+1 ≤ p) (by omega)).trans
        ((grow H h hh (by omega : i+l < p)).1 sub)
    rw [eq,List.take_length])


theorem Shallow.depth (hs : standard M) (f : Shallow M x u m) (ch : x+m ∈ children M x)
    (off : entry M 0 x ≤ entry M 0 a) (gap : HeartGap M x a r u) :
    entry M 0 (a+u) ≤ entry M 0 a + 2 := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have drop := gap.drop
  rw [entry_col M (a+u)] at drop
  simp only [TRIO.collt,heartCol] at drop
  have := X.r0p _ _ (mem_children_iff.mp ch).2
  rcases f with c|⟨c,_⟩ <;> have := X.r0p _ _ (mem_children_iff.mp c).2 <;> omega


#print axioms ClosedSpan.shallow_le
#print axioms Shallow.depth
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
