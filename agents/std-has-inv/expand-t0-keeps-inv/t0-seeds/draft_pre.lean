import Ytosk.V3AT0Abs

namespace Ytosk.AT0

open T Ytosk Ytosk.V3Main Ytosk.WfAbsW

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- A sorted list splits at a bound. -/
theorem filter_lt_split : ∀ (l : List Nat) (k : Nat), l.Pairwise (· < ·) →
    l = l.filter (fun d => decide (d < k)) ++ l.filter (fun d => !decide (d < k))
  | [], _, _ => rfl
  | a :: l, k, h => by
    have hp := List.pairwise_cons.mp h
    by_cases ha : a < k
    · simp only [List.filter_cons, ha, decide_true, if_true, Bool.not_true, List.cons_append]
      simp only [Bool.false_eq_true, if_false]
      exact congrArg (a :: ·) (filter_lt_split l k hp.2)
    · have hall : ∀ d ∈ l, ¬ d < k := fun d hd => by have := hp.1 d hd; omega
      have h1 : l.filter (fun d => decide (d < k)) = [] := by
        rw [List.filter_eq_nil_iff]; intro d hd; simpa using hall d hd
      have h2 : l.filter (fun d => !decide (d < k)) = l := by
        rw [List.filter_eq_self]; intro d hd; simpa using hall d hd
      simp only [List.filter_cons, ha, decide_false, Bool.false_eq_true, if_false, Bool.not_false, if_true,
        h1, h2, List.nil_append]

/-- The sum over the children before `k` is at most the sum over all children. -/
theorem sumN_children_prefix_le (N : Mat) (k j : Nat) (f : Nat → T)
    (hot : ∀ e ∈ children N j, isOT (f e) = true) :
    sumN (((children N j).filter (fun d => decide (d < k))).map f) ≤ sumN ((children N j).map f) := by
  conv_rhs => rw [filter_lt_split (children N j) k (children_sorted N j), List.map_append]
  apply le_sumN_append
  · intro t ht; obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht; exact hot e (List.mem_filter.mp he).1
  · intro t ht; obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht; exact hot e (List.mem_filter.mp he).1

/-- **A bump term grows from a prefix to the matrix**, when the values of the children of `j` before `k` grow. -/
theorem bumpTerm_prefix_le {N : Mat} {k : Nat} {τ σ : Valn} {i j : Nat} (hi : i < k) (hj : j < k)
    (hle : col N j = bump N i → ∀ e ∈ children N j, e < k → τ.o e ≤ σ.o e)
    (hotτ : col N j = bump N i → ∀ e ∈ children N j, e < k → isOT (τ.o e) = true)
    (hotσ : col N j = bump N i → ∀ e ∈ children N j, isOT (σ.o e) = true) :
    bumpTerm (N.take k) τ i j ≤ bumpTerm N σ i j := by
  unfold bumpTerm
  rw [col_take N hj, bump_take N hi]
  split
  · rename_i hb
    have hfx : ∀ e ∈ (children N j).filter (fun d => decide (d < k)), e ∈ children N j ∧ e < k := by
      intro e he; rw [List.mem_filter] at he; exact ⟨he.1, by simpa using he.2⟩
    have hot1 : ∀ t ∈ ((children N j).filter (fun d => decide (d < k))).map τ.o, isOT t = true := by
      intro t ht; obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht; exact hotτ hb e (hfx e he).1 (hfx e he).2
    have hot2 : ∀ t ∈ ((children N j).filter (fun d => decide (d < k))).map σ.o, isOT t = true := by
      intro t ht; obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht; exact hotσ hb e (hfx e he).1
    have hot3 : ∀ t ∈ (children N j).map σ.o, isOT t = true := by
      intro t ht; obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht; exact hotσ hb e he
    rw [children_take]
    apply omega_le_omega (isOT_sumN _ hot1) (isOT_sumN _ hot3)
    exact le_trans (sumN_le2 (forall2_map_le (fun e he => hle hb e (hfx e he).1 (hfx e he).2)) hot1 hot2)
      (sumN_children_prefix_le N k j σ.o (hotσ hb))
  · exact le_refl _

/-- A bump term is in standard form when the values under the bump child are. -/
theorem isOT_bumpTerm_loc {N : Mat} {σ : Valn} {i j : Nat}
    (h : col N j = bump N i → ∀ e ∈ children N j, isOT (σ.o e) = true) : isOT (bumpTerm N σ i j) = true := by
  unfold bumpTerm
  split
  · rename_i hb
    exact isOT_omega (isOT_sumN _ (fun t ht => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht; exact h hb e he))
  · rfl

/-- **The bump term `bumpW` grows from a prefix `N.take k` to `N`**, when the values under the bump children of
`i` before `k` grow; both bump terms are in standard form. -/
theorem bumpW_prefix_le_full {N : Mat} {k : Nat} {τ σ : Valn} {i : Nat} (hi : i < k)
    (hle : ∀ j ∈ children N i, j < k → col N j = bump N i → ∀ e ∈ children N j, e < k → τ.o e ≤ σ.o e)
    (hotτ : ∀ j ∈ children N i, j < k → col N j = bump N i → ∀ e ∈ children N j, e < k →
      isOT (τ.o e) = true)
    (hotσ : ∀ j ∈ children N i, col N j = bump N i → ∀ e ∈ children N j, isOT (σ.o e) = true) :
    bumpW (N.take k) τ i ≤ bumpW N σ i ∧ isOT (bumpW (N.take k) τ i) = true ∧
      isOT (bumpW N σ i) = true := by
  unfold bumpW
  have hfx : ∀ j ∈ (children N i).filter (fun d => decide (d < k)), j ∈ children N i ∧ j < k := by
    intro j hj; rw [List.mem_filter] at hj; exact ⟨hj.1, by simpa using hj.2⟩
  have hotT : ∀ t ∈ one :: ((children N i).filter (fun d => decide (d < k))).map (bumpTerm (N.take k) τ i),
      isOT t = true := by
    intro t ht; rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
      apply isOT_bumpTerm_loc
      intro hb e he
      rw [col_take N (hfx j hj).2, bump_take N hi] at hb
      rw [children_take, List.mem_filter] at he
      exact hotτ j (hfx j hj).1 (hfx j hj).2 hb e he.1 (by simpa using he.2)
  have hotN : ∀ l : List Nat, (∀ j ∈ l, j ∈ children N i) → ∀ t ∈ one :: l.map (bumpTerm N σ i),
      isOT t = true := by
    intro l hl t ht; rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
      exact isOT_bumpTerm_loc (hotσ j (hl j hj))
  rw [children_take]
  refine ⟨?_, isOT_omega (isOT_sumN _ hotT), isOT_omega (isOT_sumN _ (hotN _ (fun j hj => hj)))⟩
  apply omega_le_omega (isOT_sumN _ hotT) (isOT_sumN _ (hotN _ (fun j hj => hj)))
  have hle1 : sumN (one :: ((children N i).filter (fun d => decide (d < k))).map (bumpTerm (N.take k) τ i)) ≤
      sumN (one :: ((children N i).filter (fun d => decide (d < k))).map (bumpTerm N σ i)) :=
    sumN_le2 (.cons (le_refl _) (forall2_map_le (fun j hj =>
      bumpTerm_prefix_le hi (hfx j hj).2 (hle j (hfx j hj).1 (hfx j hj).2)
        (hotτ j (hfx j hj).1 (hfx j hj).2) (hotσ j (hfx j hj).1)))) hotT
      (hotN _ (fun j hj => (hfx j hj).1))
  apply le_trans hle1
  conv_rhs => rw [filter_lt_split (children N i) k (children_sorted N i), List.map_append, ← List.cons_append]
  apply le_sumN_append
  · exact hotN _ (fun j hj => (hfx j hj).1)
  · intro t ht; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    exact isOT_bumpTerm_loc (hotσ j (List.mem_filter.mp hj).1)

/-- **The bump term `bumpW` grows from a prefix `N.take k` to `N`** (`bumpW_prefix_le_full` without the standard
forms). -/
theorem bumpW_prefix_le {N : Mat} {k : Nat} {τ σ : Valn} {i : Nat} (hi : i < k)
    (hle : ∀ j ∈ children N i, j < k → col N j = bump N i → ∀ e ∈ children N j, e < k → τ.o e ≤ σ.o e)
    (hotτ : ∀ j ∈ children N i, j < k → col N j = bump N i → ∀ e ∈ children N j, e < k →
      isOT (τ.o e) = true)
    (hotσ : ∀ j ∈ children N i, col N j = bump N i → ∀ e ∈ children N j, isOT (σ.o e) = true) :
    bumpW (N.take k) τ i ≤ bumpW N σ i :=
  (bumpW_prefix_le_full hi hle hotτ hotσ).1

end Ytosk.AT0

#print axioms Ytosk.AT0.bumpW_prefix_le
