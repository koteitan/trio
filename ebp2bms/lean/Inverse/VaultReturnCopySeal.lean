import Inverse.VaultReturnLowCopy

/-! # Bound the value of the last low subtree by its source just before the rise -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {V U w : T} {l : Nat} {L P : List T}

theorem LowCopy.trace (hs : standard M) (hv : Prior M)
    (step : Visit M rk i k a 1 L P w) (heart : Heart M i a 1)
    (size : a+u < M.length) (link : HeartMatch M i a 1 u)
    (map : BranchMap (M.take (i+u)) (M.take (a+u)) i (a-i) V U)
    (f : LowCopy M i a u l) : Traceable M (i+l) (a+l) (u-l) := by
  intro x y c hx hy cand
  have := heart.before
  have := f.late
  have := f.old
  let z' := u-1
  have ku : z'+1 = u := by unfold z';omega
  obtain rfl : x = i+z' := by omega
  obtain rfl : y = a+z' := by omega
  rw [show i+l+(u-l) = i+u by omega,show a+l+(u-l) = a+u by omega]
  rw [show i+z'+1 = i+u by omega,show entry M 0 (a+l) - entry M 0 (i+l) =
    entry M 0 a - entry M 0 i by rw [link.depth f.old];omega] at cand
  have ng := unguarded (by omega : i < i+l) f.low (f.paths link (by omega) (by omega : z' < u)).1
  have low := mt (link.guarded (by omega : z' < u) (by omega) (by omega)).mpr ng
  have pa : Anc0 M i (i+z') := path_of_depth (by omega)
    (fun j h h' => heart.deep_left heart.before link j h (by omega))
  by_cases ac : a ≤ c
  · exact link.internal_target hs hv heart.before size map ku
      ((link.ancestor (by omega) (Nat.zero_le _) (link.depth (by omega : z' < u))).mp pa)
      heart.bottom low ac cand
  have base : HeartMatch M i i 0 u := by
    intro j _
    simp [heartCol,col_eq_entries]
  have ch : Chase M rk i L a (P ++ [w]) := .move .start step
  obtain ⟨lt,hc⟩ := ch.root_candidate hs base link le_rfl size ku pa heart.zero low (by omega) cand
  have hd := heart.deep_left heart.before link (i+u) (by omega) le_rfl
  obtain ⟨val,op⟩ := (hc.enlarge (by rw [Nat.add_assoc,ku];omega :
    entry M 0 i + 1 ≤ entry M 0 (i+z'+1))).realize hs hv (by omega)
  rw [Nat.add_assoc i z' 1,ku] at val op
  exact ⟨val,still_open hs (by omega) (by omega) op⟩

theorem LowCopy.seal (f : LowCopy M x a u l) (link : HeartMatch M x a 1 u)
    (before : x < a) (size : a+u < M.length)
    (sync : Synced M (x+l) (a+l) (u-l)) (guard : StrictTransfer M (x+l) (a+l) (u-l))
    (trace : Traceable M (x+l) (a+l) (u-l))
    (dep : entry M 0 (a+u) ≤ entry M 0 (x+u) + (entry M 0 a - entry M 0 x))
    (anchor : ∀ {y m c}, y+1 = a+u → Anchor M y m c →
      entry M 0 c < entry M 0 (x+u) + (entry M 0 a - entry M 0 x)) :
    Sealed.Chain M (x+l) (a+l) (u-l) := by
  have same := f.aligned link
  have := f.old
  have := f.late
  have ze := f.zero
  have zl : entry M 2 (x+l) = 0 := (same 0 (by omega)).2.2.trans ze
  have off : entry M 0 (a+l) - entry M 0 (x+l) = entry M 0 a - entry M 0 x := by
    rw [link.depth f.old];omega
  refine ⟨⟨by omega,by omega,by omega,same⟩,sync,?_,guard,trace,?_,?_⟩
  · refine ⟨⟨by rw [List.length_take];omega,by rw [entry_take M 2 (by omega),ze],?_⟩,
        ⟨by rw [List.length_take];omega,by rw [entry_take M 2 (by omega),zl],?_⟩,?_,?_,?_⟩
    · intro j hj
      rw [Nat.add_assoc a l j]
      exact anc0_to_take (f.paths link (by omega) (by omega : l+j < u)).2 (by omega)
    · intro j hj
      rw [Nat.add_assoc x l j]
      exact anc0_to_take (f.paths link (by omega) (by omega : l+j < u)).1 (by omega)
    · intro j hj
      rw [entry_take M 0 (by omega),entry_take M 0 (by omega),
        entry_take M 0 (by omega),entry_take M 0 (by omega)]
      exact (same j hj).1.symm
    · intro j hj
      rw [entry_take M 1 (by omega),entry_take M 1 (by omega)]
      exact (same j hj).2.1.symm
    · intro j hj
      rw [entry_take M 2 (by omega),entry_take M 2 (by omega)]
      exact (same j hj).2.2.symm
  · rw [show a+l+(u-l) = a+u by omega,show x+l+(u-l) = x+u by omega,off]
    exact dep
  intro y m c hy hc
  rw [show x+l+(u-l) = x+u by omega,off]
  exact anchor (by omega) hc



theorem ClosedSpan.source_le {B : List T}
    (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n)
    (last : LastRise M rk y B i k a L P w)
    (v : FinalReplay M x y b i a r u P)
    (gap : HeartGap M x a (r+1) u) (child : x+u ∈ children M x)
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
  have dep : entry M 0 (a+u) ≤ entry M 0 a + 1 := by
    have := X.r0p _ _ (mem_children_iff.mp child).2
    have := v.finish.depth
    have drop := gap.drop
    rw [entry_col M (a+u)] at drop
    simp only [TRIO.collt,heartCol] at drop
    omega
  have sealed' := f.seal v.link last.heart.before gap.size sync guard trace (by omega) (by
    intro e m c he hc
    have ha : Anc0 M a e := by
      rw [show e = a+u-1 by omega]
      exact v.target.path
    have eq : entry M 0 c = entry M 0 (e+1) := e0_of_col hc.eq
    rw [he] at eq
    have shape : entry M 0 c = entry M 0 m + 1 := e0_of_col hc.shape
    by_contra! bad
    obtain rfl : m = a := by
      by_contra ne
      rcases anc0_total (anc0_of_par M 1 _ _ hc.par) ha with p|p
      · have := anc0_e0_lt p ne;omega
      have := anc0_e0_lt p (Ne.symm ne);omega
    have next := hc.right
    rw [he] at next
    have mid := par1_entry_lt hc.par
    have e' := hc.eq.symm.trans hc.shape
    rw [he] at e'
    have := e1_of_col e'
    have := e2_of_col e'
    have := last.heart.bottom
    exact (v.finish.toFit.direct_drop H.std gap child (anc0_of_child next)).2 ⟨by omega,by omega⟩)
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

#print axioms ClosedSpan.source_le
#print axioms LowCopy.trace
#print axioms LowCopy.seal
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
