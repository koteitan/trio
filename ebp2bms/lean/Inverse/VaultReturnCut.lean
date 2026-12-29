import Inverse.VaultReturnDrop

/-! # The first unequal columns of two sibling suffixes

S1 compares just the subtrees. By restarting the comparison at a later
pair of siblings of the same parent we can compare the entire suffixes,
including overlap. The first unequal column gives a canonical place to
cut the left suffix. All calls on the equal parts agree at the two cuts
immediately before that column.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay
open Principal (standard)
variable {M : Mat} {d i j p n k c m x q s t : Nat}

theorem subtrees (hs : standard M) (hd : d ∈ children M i) (hj : j ∈ children M i)
    (hlt : d < j) : seqLtB (subT M d) (subT M j) = false := by
  obtain ⟨A,B,h⟩ := List.append_of_mem hd
  have hb : j ∈ B := by
    have hh := children_sorted M i
    rw [h] at hh hj
    rcases List.mem_append.mp hj with hm|hm
    · exact ((List.pairwise_append.mp hh).2.2 _ hm d (by simp)).not_ge hlt.le |>.elim
    exact (List.mem_cons.mp hm).resolve_left hlt.ne'
  have le := T0H10Core.sibling_subtree_bound (S1_std hs.1) i B A d h j hb
  apply Bool.eq_false_iff.mpr
  intro hlt
  have strict := (seqLtB_iff_seqlex _ _).mp hlt
  rcases le with he|hle
  · rw [he] at strict
    exact seqlex_irrefl _ strict
  exact seqlex_irrefl _ (TRIO.seqlex_trans strict hle)

def tailAt (M : Mat) (d t : Nat) :=
  (M.drop (d+t)).takeWhile (fun c => decide (entry M 0 d < c.1))

theorem tail_step (hl : d+t < M.length) (he : entry M 0 d < entry M 0 (d+t)) :
    tailAt M d t = col M (d+t) :: tailAt M d (t+1) := by
  unfold tailAt
  rw [List.drop_eq_getElem_cons hl,← col_getElem' hl,List.takeWhile_cons,
    if_pos (show decide (entry M 0 d < (col M (d+t)).1) = true from decide_eq_true he)]
  rfl

theorem tail_order (hseq : seqLtB (subT M d) (subT M j) = false)
    (hlt : d < j) (hl : j+t < M.length) (ht : 0 < t)
    (hb : EqBlock M d j t) (he : ∀ s, 0 < s → s < t → entry M 0 d < entry M 0 (d+s)) :
    seqLtB (tailAt M d t) (tailAt M j t) = false := by
  induction t,ht using Nat.le_induction with
  | base => exact (seqLtB_cons_false hseq).2 (hb 0 (by omega))
  | succ t ht ih =>
    have h := ih (by omega) (fun u hu => hb u (by omega)) (fun u hu h => he u hu (by omega))
    have hd := he t ht (by omega)
    have hj : entry M 0 j < entry M 0 (j+t) := by
      have h₀ : entry M 0 d = entry M 0 j := hb.e0 (t:=0) (by omega)
      rwa [← h₀,← hb.e0 (t:=t) (by omega)]
    rw [tail_step (by omega) hd,tail_step (by omega) hj] at h
    exact (seqLtB_cons_false h).2 (hb t (by omega))

theorem later (h : d ∈ children M i) (hl : d+s < M.length)
    (he : entry M 0 (d+s) = entry M 0 d)
    (hwin : ∀ t, t < s → entry M 0 d ≤ entry M 0 (d+t)) :
    d+s ∈ children M i := by
  obtain ⟨hi,hd,hw⟩ := (par0_spec M).mp (mem_children_iff.mp h).2
  refine mem_children_iff.mpr ⟨hl,(par0_spec M).mpr ⟨by omega,by omega,?_⟩⟩
  intro x hx hu
  rcases lt_or_ge x d with h|h
  · have := hw x hx h
    omega
  have hh := hwin (x-d) (by omega)
  rw [show d+(x-d) = x by omega] at hh
  omega

/-- If two sibling suffixes agree for t columns, the next column
of the left suffix is at least that of the right suffix. -/
theorem suffix (hs : standard M) (hd : d ∈ children M i) (hj : j ∈ children M i)
    (hlt : d < j) (hl : j+t < M.length) (hb : EqBlock M d j t) :
    colLe (col M (j+t)) (col M (d+t)) := by
  induction t using Nat.strong_induction_on generalizing d j with
  | h t ih =>
    have X := (sInvXJ_std hs.1 hs.2).1
    have h₀ : entry M 0 d = entry M 0 j := by
      rw [X.r0p _ _ (mem_children_iff.mp hd).2, X.r0p _ _ (mem_children_iff.mp hj).2]
    have hw : ∀ u, u ≤ j-d → entry M 0 d ≤ entry M 0 (d+u) := by
      intro u hu
      rcases lt_or_eq_of_le (show d+u ≤ j by omega) with h|h
      · have := (mem_children hd).1
        have := ((par0_spec M).mp (mem_children_iff.mp hj).2).2.2 (d+u) (by omega) h
        omega
      rw [h,h₀]
    have both (u) (hu : u ≤ t) (hgap : u ≤ j-d)
        (ha : entry M 0 (d+u) = entry M 0 d) (hb' : entry M 0 (j+u) = entry M 0 j) :
        d+u ∈ children M i ∧ j+u ∈ children M i := by
      refine ⟨later hd (by omega) ha (fun v hv => hw v (by omega)),
        later hj (by omega) hb' ?_⟩
      intro v hv
      rw [← h₀,← hb.e0 (t:=v) (by omega)]
      exact hw _ (by omega)
    by_cases hcut : ∃ u, 0 < u ∧ u < t ∧ u ≤ j-d ∧ entry M 0 (d+u) = entry M 0 d
    · obtain ⟨u,hu,hut,hgap,he⟩ := hcut
      obtain ⟨hd',hj'⟩ := both u hut.le hgap he (by rw [← hb.e0 hut,he,h₀])
      have heq : EqBlock M (d+u) (j+u) (t-u) := by
        intro v hv
        rw [Nat.add_assoc,Nat.add_assoc]
        exact hb _ (by omega)
      have ht := ih (t-u) (by omega) hd' hj' (by omega) (by omega) heq
      rwa [show d+u+(t-u) = d+t by omega,show j+u+(t-u) = j+t by omega] at ht
    have ht : t ≤ j-d := by
      by_contra! h
      exact hcut ⟨j-d,by omega,h,le_rfl,by rw [show d+(j-d) = j by omega,h₀]⟩
    have hwin : ∀ u, 0 < u → u < t → entry M 0 d < entry M 0 (d+u) := by
      intro u hu hut
      have := hw u (by omega)
      exact lt_of_le_of_ne this (fun he => hcut ⟨u,hu,hut,by omega,he.symm⟩)
    by_cases ht0 : t = 0
    · subst t
      exact AQS.sib_colLe X.loc.1 hd hj hlt.le
    have hfloor := hw t ht
    by_cases hdeep : entry M 0 j < entry M 0 (j+t)
    · have hseq := tail_order (subtrees hs hd hj hlt) hlt hl (by omega) hb hwin
      rw [tail_step hl hdeep] at hseq
      unfold tailAt at hseq
      rw [List.drop_eq_getElem_cons (show d+t < M.length by omega),
        ← col_getElem' (show d+t < M.length by omega),List.takeWhile_cons] at hseq
      split at hseq
      · exact colLtB_false (seqLtB_cons_false hseq).1
      simp [seqLtB] at hseq
    rcases lt_or_ge (entry M 0 (j+t)) (entry M 0 (d+t)) with h|h
    · exact .inl h
    obtain ⟨hd',hj'⟩ := both t le_rfl ht (by omega) (by omega)
    exact AQS.sib_colLe X.loc.1 hd' hj' (by omega)

structure Gap (M : Mat) (d j t : Nat) : Prop where
  before : d < j
  size : j+t < M.length
  same : EqBlock M d j t
  drop : colLtB (col M (j+t)) (col M (d+t)) = true

theorem gap (hs : standard M) (hd : d ∈ children M i) (hj : j ∈ children M i)
    (hlt : d < j) (hne : ¬ EqBlock M d j (M.length-j)) : ∃ t, Gap M d j t := by
  classical
  unfold EqBlock at hne
  push Not at hne
  let t := Nat.find hne
  have hts : t < M.length-j ∧ col M (d+t) ≠ col M (j+t) := Nat.find_spec hne
  have heq : EqBlock M d j t := by
    intro u hu
    by_contra h
    exact (Nat.find_min hne hu) ⟨by omega,h⟩
  refine ⟨t,hlt,by omega,heq,?_⟩
  have hle := suffix hs hd hj hlt (by omega) heq
  have hdiff := hts.2
  unfold colLe at hle
  unfold colLtB
  rw [decide_eq_true_eq]
  rw [entry_col M (d+t),entry_col M (j+t)] at hle hdiff ⊢
  simp only [ne_eq,Prod.mk.injEq] at hle hdiff ⊢
  omega

theorem Gap.lower (g : Gap M d j t) (h : EqBlock M d j s) : s ≤ t := by
  by_contra! hlt
  have h' := g.drop
  rw [h _ hlt] at h'
  simp [colLtB] at h'

/-- Every corresponding call agrees at every pair of cuts within
the common part. This also holds when the copies overlap. -/
def Synced (M : Mat) (d j t : Nat) :=
  ∀ s, s ≤ t → ∀ u, u < s →
    (valuation (M.take (d+s))).o (d+u) = (valuation (M.take (j+s))).o (j+u) ∧
    (valuation (M.take (d+s))).v (d+u) = (valuation (M.take (j+s))).v (j+u)

theorem synced (hs : standard M) (hv : Prior M) (hd : d ∈ children M i)
    (hj : j ∈ children M i) (g : Gap M d j t) : Synced M d j t := by
  intro s hst u hus
  have hdj := g.before
  have hl := g.size
  have len : (M.take (j+s)).length = j+s := by rw [List.length_take];omega
  have h₁ : d ∈ children (M.take (j+s)) i := by
    rw [children_take,List.mem_filter]
    exact ⟨hd,by simp;omega⟩
  have h₂ : j ∈ children (M.take (j+s)) i := by
    rw [children_take,List.mem_filter]
    exact ⟨hj,by simp;omega⟩
  have he : EqBlock (M.take (j+s)) d j ((M.take (j+s)).length-j) := by
    rw [len]
    intro a ha
    rw [col_take M (by omega : d+a < j+s),col_take M (by omega : j+a < j+s)]
    exact g.same _ (by omega)
  have hp : Prior (M.take (j+s)) := by
    intro a ha
    rw [List.take_take,min_eq_left (by omega)]
    exact hv a (by omega)
  have ins := ReturnTree.overlap_insert h₁ h₂ hdj he
  rw [len,show j+s-j = s by omega] at ins
  have heq := insert_eq (Sibling.take hs) hp (by omega) ins
    (by omega : d ≤ d+u) (by omega)
  rw [List.take_take,min_eq_left (by omega),show d+u+(j-d) = j+u by omega] at heq
  exact heq

open ReturnTree

/-- For a return at level zero a depth shift gives the same
synchronization as insertion between siblings. -/
theorem shifted (hs : standard M) (ha : Anc0 M i k) (hik : i < k)
    (hz : entry M 1 i = 0) (hl : k+t ≤ M.length)
    (he : Aligned M i k t) : Synced M i k t := by
  intro s hst u hus
  have ht := Sibling.take (i:=k+s) hs
  have len : (M.take (k+s)).length = k+s := by rw [List.length_take];omega
  have hpath : Anc0 (M.take (k+s)) i k :=
    (anc0_congr_le (B:=k) (fun _ h => par_take M 0 _ (by omega : _ < k+s)) le_rfl).mpr ha
  have hh : Aligned (M.take (k+s)) i k s := by
    intro a hu
    rw [entry_take M 0 (by omega),entry_take M 0 (by omega),
      entry_take M 0 (by omega),entry_take M 0 (by omega),
      entry_take M 1 (by omega),entry_take M 1 (by omega),
      entry_take M 2 (by omega),entry_take M 2 (by omega)]
    exact he a (by omega)
  have hh' := aligned_shift hpath hik (by rw [entry_take M 1 (by omega),hz])
    (by omega) len.symm hh
  rw [List.take_take,min_eq_left (by omega)] at hh'
  have hl' := Sibling.take (i:=i+s) hs
  exact hh'.flip.values (consistent hl'.1 hl'.2) (consistent ht.1 ht.2)
    (Classical.choose_spec (rk_std hl'.1 hl'.2)) hus

/-- The change at an internal offset of a matching block can be
measured from exactly the same value on both sides. -/
theorem Synced.baseline (sync : Synced M d j t) (hs : standard M) (hv : Prior M)
    (hdj : d < j) (hl : j+t < M.length) (hu : s < t) :
    (valuation (M.take (j+t))).o (j+s) ≤ (valuation (M.take (d+t+1))).o (d+s) ∧
    (valuation (M.take (j+t))).v (j+s) ≤ (valuation (M.take (d+t+1))).v (d+s) := by
  obtain ⟨ho,hv'⟩ := sync t le_rfl s hu
  rw [← ho,← hv']
  exact ⟨prior_le hs hv (by omega) (by omega) (by omega),
    prior_v_le hs hv (by omega) (by omega) (by omega)⟩

#print axioms suffix
#print axioms gap
#print axioms synced
#print axioms shifted
#print axioms Synced.baseline
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
