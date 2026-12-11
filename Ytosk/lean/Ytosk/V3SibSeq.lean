/-
**Equal blocks of columns** (c2-chain-path, 2026-12-11).

The candidate route for `RootHiCopy` (agents, c2-chain-path): under the premise the last two counted children `d`, `c₀`
of `r` have equal row-0 subtrees, and equal sibling subtrees give the copies (`SubCopy`). This file starts the last
step: inside two blocks of equal columns that are row-0 subtrees, the row-0 parent is at the same offset.

- `EqBlock M x y s`: `col M (x + t) = col M (y + t)` for `t < s`.
- `par0_block`: if every column `x + t` (`0 < t < s`) has row 0 above `x`, then the row-0 parent of `x + t` is some
  `x + u` with `u < t`, and the row-0 parent of `y + t` is `y + u`.
- `SubBlock M x s`: `[x, x + s)` is the row-0 subtree of `x`. `SubBlock.par0_in`: a child of a column of the block is
  in the block.
- `children_eqBlock`: for equal subtree blocks, the children of `x + t` and `y + t` are at the same offsets (the field
  `ch` of `SubCopy`). `filter_range_window` is the list step.
-/
import Ytosk.V3SubCopy

namespace Ytosk

open T

/-- Columns `x + t` and `y + t` agree for `t < s`. -/
def EqBlock (M : Mat) (x y s : Nat) : Prop := ∀ t, t < s → col M (x + t) = col M (y + t)

theorem EqBlock.e0 {M : Mat} {x y s : Nat} (h : EqBlock M x y s) {t : Nat} (ht : t < s) :
    entry M 0 (x + t) = entry M 0 (y + t) :=
  AC2.entry_eq_of_col (h t ht) 0 (by omega)

/-- **The row-0 parent inside equal blocks.** -/
theorem par0_block {M : Mat} {x y s t : Nat} (hB : EqBlock M x y s)
    (hx : ∀ w, 0 < w → w < s → entry M 0 x < entry M 0 (x + w)) (ht0 : 0 < t) (hts : t < s) :
    ∃ u, u < t ∧ par M 0 (x + t) = some (x + u) ∧ par M 0 (y + t) = some (y + u) := by
  have hy : ∀ w, 0 < w → w < s → entry M 0 y < entry M 0 (y + w) := by
    intro w hw0 hws
    have h0 := hB.e0 (t := 0) (by omega)
    have hw := hB.e0 hws
    simp only [Nat.add_zero] at h0
    rw [← h0, ← hw]; exact hx w hw0 hws
  obtain ⟨a, ha⟩ : ∃ a, par M 0 (x + t) = some a := by
    cases hp : par M 0 (x + t) with
    | some a => exact ⟨a, rfl⟩
    | none =>
      exfalso
      have := par0_some_of (M := M) (a := x) (b := x + t) (by omega) (by simpa using hx t ht0 hts)
      obtain ⟨p, hp'⟩ := this
      rw [hp] at hp'; exact absurd hp' (by simp)
  obtain ⟨hat, hlt, hbet⟩ := (par0_spec M).mp ha
  have hax : x ≤ a := by
    by_contra hcon
    have := hbet x (by omega) (by omega)
    have := hx t ht0 hts
    omega
  refine ⟨a - x, by omega, by rw [show x + (a - x) = a by omega]; exact ha, ?_⟩
  rw [par0_spec]
  refine ⟨by omega, ?_, ?_⟩
  · have h1 := hB.e0 (t := a - x) (by omega)
    have h2 := hB.e0 hts
    rw [show x + (a - x) = a by omega] at h1
    rw [← h1, ← h2]; exact hlt
  · intro j hj1 hj2
    have h1 := hB.e0 (t := j - y) (by omega)
    have h2 := hB.e0 hts
    rw [show y + (j - y) = j by omega] at h1
    rw [← h1, ← h2]
    exact hbet (x + (j - y)) (by omega) (by omega)

/-- A filter of `range n` whose predicate holds only in the window `[x, x + s)`. -/
theorem filter_range_window {p : Nat → Bool} {x s n : Nat} (hn : x + s ≤ n)
    (hp : ∀ i, p i = true → x ≤ i ∧ i < x + s) :
    (List.range n).filter p = ((List.range s).filter (fun w => p (x + w))).map (x + ·) := by
  have hsplit : List.range n = List.range' 0 x ++ (List.range' x s ++ List.range' (x + s) (n - (x + s))) := by
    have e := @List.range'_append_1 0 x (s + (n - (x + s)))
    simp only [Nat.zero_add] at e
    rw [List.range'_append_1, e, List.range_eq_range']
    congr 1; omega
  rw [hsplit, List.filter_append, List.filter_append]
  have h1 : (List.range' 0 x).filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi hpi
    have := (hp i hpi).1
    rw [List.mem_range'] at hi
    omega
  have h3 : (List.range' (x + s) (n - (x + s))).filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi hpi
    have := (hp i hpi).2
    rw [List.mem_range'] at hi
    omega
  rw [h1, h3, List.nil_append, List.append_nil, List.range'_eq_map_range, List.filter_map]
  rfl

/-- `[x, x + s)` is the row-0 subtree of `x`: inside the matrix, every later column of it is above `x`, and the column
after it (if any) is not. -/
def SubBlock (M : Mat) (x s : Nat) : Prop :=
  x + s ≤ M.length ∧ (∀ w, 0 < w → w < s → entry M 0 x < entry M 0 (x + w)) ∧
    (x + s < M.length → entry M 0 (x + s) ≤ entry M 0 x)

/-- A row-0 child of a column of the block lies in the block. -/
theorem SubBlock.par0_in {M : Mat} {x s t i : Nat} (hS : SubBlock M x s) (ht : t < s)
    (hi : par M 0 i = some (x + t)) : x ≤ i ∧ i < x + s := by
  obtain ⟨hlen, hin, hout⟩ := hS
  have hiN : i < M.length := by
    by_contra hc
    exact par0_out (M := M) (c := i) (p := x + t) (by omega) hi
  obtain ⟨hti, hlt, hbet⟩ := (par0_spec M).mp hi
  have hxt : entry M 0 x ≤ entry M 0 (x + t) := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; simp
    · exact Nat.le_of_lt (hin t h0 ht)
  refine ⟨by omega, ?_⟩
  by_contra hc
  have hxs : x + s < M.length := by omega
  have ho := hout hxs
  rcases Nat.lt_or_ge (x + s) i with h1 | h1
  · have := hbet (x + s) (by omega) h1
    omega
  · have : i = x + s := by omega
    subst this
    omega

/-- **Children inside equal subtree blocks** are at the same offsets. -/
theorem children_eqBlock {M : Mat} {x y s t : Nat} (hB : EqBlock M x y s) (hx : SubBlock M x s)
    (hy : SubBlock M y s) (ht : t < s) :
    ∃ L : List Nat, (∀ u ∈ L, u < s) ∧ children M (x + t) = L.map (x + ·) ∧
      children M (y + t) = L.map (y + ·) := by
  have hwx : ∀ i, decide (par M 0 i = some (x + t)) = true → x ≤ i ∧ i < x + s := by
    intro i hi; exact hx.par0_in ht (of_decide_eq_true hi)
  have hwy : ∀ i, decide (par M 0 i = some (y + t)) = true → y ≤ i ∧ i < y + s := by
    intro i hi; exact hy.par0_in ht (of_decide_eq_true hi)
  have hcx : children M (x + t) = ((List.range s).filter
      (fun w => decide (par M 0 (x + w) = some (x + t)))).map (x + ·) := by
    unfold children; exact filter_range_window hx.1 hwx
  have hcy : children M (y + t) = ((List.range s).filter
      (fun w => decide (par M 0 (y + w) = some (y + t)))).map (y + ·) := by
    unfold children; exact filter_range_window hy.1 hwy
  have hfe : (List.range s).filter (fun w => decide (par M 0 (y + w) = some (y + t))) =
      (List.range s).filter (fun w => decide (par M 0 (x + w) = some (x + t))) := by
    apply List.filter_congr
    intro w hw
    rw [List.mem_range] at hw
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · subst h0
      have ex : ¬ par M 0 x = some (x + t) := fun h => by
        have := ((par0_spec M).mp h).1; omega
      have ey : ¬ par M 0 y = some (y + t) := fun h => by
        have := ((par0_spec M).mp h).1; omega
      simp only [Nat.add_zero]
      rw [decide_eq_false ex, decide_eq_false ey]
    · obtain ⟨u, _, hux, huy⟩ := par0_block hB hx.2.1 h0 hw
      rw [hux, huy]
      by_cases hut : u = t
      · subst hut; simp
      · have e1 : ¬ (some (x + u) = some (x + t)) := fun h => hut (by simp at h; omega)
        have e2 : ¬ (some (y + u) = some (y + t)) := fun h => hut (by simp at h; omega)
        rw [decide_eq_false e1, decide_eq_false e2]
  refine ⟨(List.range s).filter (fun w => decide (par M 0 (x + w) = some (x + t))), ?_, hcx, ?_⟩
  · intro u hu
    exact List.mem_range.mp (List.mem_filter.mp hu).1
  · rw [hcy, hfe]

end Ytosk
