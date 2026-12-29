import Inverse.VaultReturnLeafGuard

/-! # The changing slot is either active, or strictly increases despite a closed left branch -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {l : Nat} {D F : List Nat}

theorem old_zero (hs : standard M) (hz : entry M 2 i = 1)
    (mem : c ∈ CL (M.take u) i) :
    c ∈ children M i ∧ c < u ∧ entry M 2 c = 0 := by
  have cnt : Counted (M.take u) i c := of_decide_eq_true (List.mem_filter.mp mem).2
  have ch := cl_mem_children mem
  rw [children_take,List.mem_filter] at ch
  have lt : c < u := of_decide_eq_true ch.2
  refine ⟨ch.1,lt,nonbump_zero hs hz ch.1 (fun e => cnt.1 ?_)⟩
  rw [col_take _ lt,bump_take _ ((mem_children ch.1).1.trans lt),e]

theorem zero_after (hs : standard M) (hz : entry M 2 i = 1)
    (hc : c ∈ children M i) (zero : entry M 2 c = 0)
    (hk : k ∈ children M i) (le : c ≤ k) : entry M 2 k = 0 := by
  apply nonbump_zero hs hz hk
  intro e
  have h : entry M 2 c = 1 := e2_of_col (before_bump hs hk e hc le)
  omega

theorem StableTail.position (hs : standard M) (hv : Prior M)
    (f : StableFrame M x b a r u m) (y : StableTail M x b a u m l D F)
    (eq : (valuation (M.take (a+u))).o (a+l) = (valuation M).o (a+l)) :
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
  have top := (f.source.high _ f.left (by omega)).2
  have top' := (f.target.high _ (cl_mem_children f.right) (by omega)).2
  obtain ⟨lc',ll,zl⟩ := old_zero hs top lc
  obtain ⟨rc',rl,zr⟩ := old_zero hs top' rc
  obtain ⟨k,R,rfl⟩ := List.exists_cons_of_ne_nil (y.change eq)
  have mem : k ∈ CL M (a+m) := by simp [ef]
  have child := cl_mem_children mem
  have late : a+u ≤ k := by
    by_contra! early
    have zero := nonbump_zero hs top' child
      (show Counted M (a+m) k from of_decide_eq_true (List.mem_filter.mp mem).2).1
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
  have bot := zero_after hs top lc' zl hj le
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
  exact head_le (y.tail (y.high.antisymm (eq.symm.trans_le y.low)))


#print axioms StableTail.position
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
