import Inverse.VaultReturnLevelFrame

/-! # Any further child after a tie must be at the cut on both sides -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

theorem Level.old (hs : standard M) (lev : Level M i) (mem : k ∈ CL (M.take u) i) :
    k ∈ children M i ∧ k < u ∧ entry M 2 k = 0 := by
  have ch := cl_mem_children mem
  rw [children_take,List.mem_filter] at ch
  exact ⟨ch.1,of_decide_eq_true ch.2,lev.child_zero hs ch.1⟩

theorem Level.last_child (hs : standard M) (lev : Level M i) {A : List Nat}
    (eq : CL (M.take u) i = A ++ [c]) : (children (M.take u) i).getLast? = some c := by
  have e : CL (M.take u) i = children (M.take u) i := by
    apply List.filter_eq_self.mpr
    intro k hk
    rw [children_take,List.mem_filter] at hk
    apply decide_eq_true
    apply counted_zero
    rw [entry_take M 2 (of_decide_eq_true hk.2 : k < u),lev.child_zero hs hk.1]
  rw [← e,eq];simp

theorem LevelTail.next (hs : standard M) (hv : Prior M)
    (f : LevelFrame M x b a r u m) (y : LevelTail M x b a u m l D F)
    (ne : F ≠ []) (eq : (valuation (M.take b)).o (x+l) = (valuation M).o (a+l)) :
    Anc0 M (x+l) (x+u) ∨
    ∃ k, x+u ∈ children M (x+m) ∧ entry M 2 (x+u) = 0 ∧
      a+u ∈ children M (a+m) ∧ k ∈ CL M (a+m) ∧ a+u ≤ k ∧
      (valuation (M.take b)).o (x+u) ≤ (valuation M).o k := by
  have := f.inside
  have := f.len
  have := f.size
  have := f.before
  have al := f.gap.size
  obtain ⟨A,ea,er,ed,ef⟩ := y.old
  have lc : x+l ∈ CL (M.take (x+u)) (x+m) := by simp [ea]
  have rc : a+l ∈ CL (M.take (a+u)) (a+m) := by simp [er]
  obtain ⟨lc',ll,zl⟩ := f.left.old hs lc
  obtain ⟨rc',rl,zr⟩ := f.right.old hs rc
  obtain ⟨k,R,rfl⟩ := List.exists_cons_of_ne_nil ne
  have mem : k ∈ CL M (a+m) := by simp [ef]
  have child := cl_mem_children mem
  have late : a+u ≤ k := by
    by_contra! early
    have zero := f.right.child_zero hs child
    have old := zero_take child zero early
    rw [er] at old
    have ord := cl_sorted M (a+m)
    rw [ef,← List.singleton_append (x:=a+l),← List.append_assoc] at ord
    exact lt_irrefl _ ((List.pairwise_append.mp ord).2.2 _ old _ List.mem_cons_self)
  have path := anc_between (anc0_of_child child) (a+u) (by omega) late
  have anc := high_ancestor f.gap f.inside path
  obtain ⟨j,hj,sub⟩ := child_toward anc (by omega) (by omega)
  have le : x+l ≤ j := le_of_not_gt fun lt =>
    not_anc_sib hj lc' lt.ne (anc_between sub _ lt.le (by omega))
  have bot := f.left.child_zero hs hj
  rcases sub.le.lt_or_eq with lt|e
  · obtain ⟨B,eb⟩ := last_on_path (zero_take hj bot lt) sub
    have ex : j = x+l := by simpa using congrArg List.getLast? (eb.symm.trans ea)
    exact .inl (ex ▸ sub)
  subst j
  have ch : a+u ∈ children M (a+m) := by
    obtain ⟨q,hq,hpath⟩ := child_toward path (by omega) al
    have X := (sInvXJ_std hs.1 hs.2).1
    have := X.r0p _ _ (mem_children_iff.mp hj).2
    have := X.r0p _ _ (mem_children_iff.mp hq).2
    have := f.gap.same.depth f.inside
    have drop := f.gap.drop
    rw [entry_col M (a+u)] at drop
    simp only [TRIO.collt,heartCol] at drop
    obtain rfl : q = a+u := by
      by_contra hn
      have := anc0_e0_lt hpath hn
      omega
    exact hq
  refine .inr ⟨k,hj,bot,ch,mem,late,?_⟩
  obtain ⟨S,es⟩ := short_cl hs hv (by omega : x+u+1 ≤ b) f.size.le (x+m)
  rw [cl_snoc hs hv hj (zero_take hj bot (by omega)),ea,List.append_assoc,
    List.singleton_append,List.append_assoc,List.cons_append,List.nil_append] at es
  have ed' := (List.cons.inj (List.append_cancel_left (ed.symm.trans es))).2
  subst D
  exact head_le (y.tail eq)



theorem LevelTail.continue_left (hs : standard M)
    (f : LevelFrame M x b a r u m) (y : LevelTail M x b a u m l D F)
    (active : Anc0 M (x+m) (x+u))
    (eq : (valuation (M.take b)).o (x+l) = (valuation M).o (a+l))
    (empty : F = []) : Anc0 M (x+l) (x+u) := by
  have := f.inside
  have := f.len
  have := f.size
  have no := y.tail eq
  rw [empty,List.map_nil] at no
  have nil : D = [] := by
    cases D with
    | nil => rfl
    | cons d D => exact (no (.inl ⟨_,_,rfl⟩)).elim
  obtain ⟨A,ea,_,ed,_⟩ := y.old
  rw [nil] at ed
  have last := f.left.last_child hs ed
  have := (f.left.old hs (show x+l ∈ CL (M.take (x+u)) (x+m) by simp [ea])).2.1
  exact anc0_of_take (anc0_last_child last (anc0_to_take active (by omega)) (by omega)
    (by rw [List.length_take];omega))

theorem LevelTail.step (hs : standard M) (hv : Prior M)
    (f : LevelFrame M x b a r u m) (y : LevelTail M x b a u m l D F)
    (change : Anc0 M (x+m) (x+u) ∨ (valuation (M.take (a+u))).o (a+m) < (valuation M).o (a+m))
    (eq : (valuation (M.take b)).o (x+l) = (valuation M).o (a+l)) :
    Anc0 M (x+l) (x+u) ∨ (valuation (M.take (a+u))).o (a+l) < (valuation M).o (a+l) ∨
    ∃ k, x+u ∈ children M (x+m) ∧ entry M 2 (x+u) = 0 ∧
      a+u ∈ children M (a+m) ∧ k ∈ CL M (a+m) ∧ a+u ≤ k ∧
      (valuation (M.take b)).o (x+u) ≤ (valuation M).o k := by
  by_cases nil : F = []
  · rcases change with active|gain
    · exact .inl (y.continue_left hs f active eq nil)
    exact .inr (.inl ((y.low.trans_eq eq).lt_of_ne (fun e => y.change gain e nil)))
  rcases y.next hs hv f nil eq with active|next
  · exact .inl active
  exact .inr (.inr next)


#print axioms LevelTail.next
#print axioms LevelTail.step
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
