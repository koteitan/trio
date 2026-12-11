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
- `par1_eqBlock`: if moreover `x` and `y` are siblings (`P_0(x) = P_0(y)`), `P_1` of `x + t` and of `y + t` correspond
  (`AC2.Corr`, the field `p1` of `SubCopy`). `climb_eqBlock` is the climb, `climb_fuel` removes the fuel.
- `par1_eqBlock_up`: the same for blocks whose heads are not siblings but have parents `px`, `py` with equal columns
  and the same parent, when the head has the row-1 entry of its parent (the bump subtrees of `d` and `c₀`).
  `climb_eqBlock_up` is the climb.
- `subCopy_of_block`: so equal bump subtrees give `SubCopy` from the hypotheses `upg` and `isUpg` alone.
- `par1_same_before`: for disjoint subtree blocks, a `P_1` that is the same column on both sides is before both blocks
  (`anc_before_block`), the strong form of `Corr` that a proof of `upg` needs.
- Not done: the field `upg` (at the last column of a block the next column is outside, so it needs facts about the
  columns after the blocks) and `isUpg` (no column outside upgrades into the blocks).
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

/-- Enough fuel gives the same climb. -/
theorem climb_fuel {step : Nat → Option Nat} (hs : ∀ q q', step q = some q' → q' < q) (ok : Nat → Bool) :
    ∀ f g q, q < f → q < g → climb step ok f (some q) = climb step ok g (some q)
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, g + 1, q, hf, hg => by
    simp only [climb]
    split
    · rfl
    · cases hq : step q with
      | none => simp [climb_none]
      | some q' =>
        have := hs q q' hq
        exact climb_fuel hs ok f g q' (by omega) (by omega)

theorem corr_refl (x y s : Nat) : ∀ v, AC2.Corr x y s v v
  | none => trivial
  | some _ => Or.inl rfl

theorem par0_lt (M : Mat) : ∀ q q', par M 0 q = some q' → q' < q :=
  fun _ _ h => ((par0_spec M).mp h).1

/-- **The row-0 climb inside equal subtree blocks of siblings** ends at the same offset or at the same column. -/
theorem climb_eqBlock {M : Mat} {x y s : Nat} (hB : EqBlock M x y s) (hx : SubBlock M x s)
    (hsib : par M 0 x = par M 0 y) {ok : Nat → Bool} (hok : ∀ w, w < s → ok (x + w) = ok (y + w)) :
    ∀ f w, w < s → AC2.Corr x y s (climb (par M 0) ok f (some (x + w))) (climb (par M 0) ok f (some (y + w)))
  | 0, _, _ => trivial
  | f + 1, w, hw => by
    simp only [climb]
    rw [← hok w hw]
    split
    · exact Or.inr ⟨w, hw, rfl, rfl⟩
    · rcases Nat.eq_zero_or_pos w with h0 | h0
      · subst h0
        simp only [Nat.add_zero]
        rw [hsib]
        exact corr_refl x y s _
      · obtain ⟨u, hu, hux, huy⟩ := par0_block hB hx.2.1 h0 hw
        rw [hux, huy]
        exact climb_eqBlock hB hx hsib hok f u (by omega)

/-- **`P_1` inside equal subtree blocks of siblings** (the field `p1` of `SubCopy`). -/
theorem par1_eqBlock {M : Mat} {x y s t : Nat} (hB : EqBlock M x y s) (hx : SubBlock M x s)
    (hsib : par M 0 x = par M 0 y) (ht : t < s) :
    AC2.Corr x y s (par M 1 (x + t)) (par M 1 (y + t)) := by
  have hp1 : ∀ n, par M 1 n = climb (par M 0) (fun q => decide (entry M 1 q < entry M 1 n)) (n + 1)
      (par M 0 n) := fun n => rfl
  have he1 : entry M 1 (x + t) = entry M 1 (y + t) := AC2.entry_eq_of_col (hB t ht) 1 (by omega)
  rw [hp1, hp1, ← he1]
  set ok : Nat → Bool := fun q => decide (entry M 1 q < entry M 1 (x + t)) with hokd
  have hok : ∀ w, w < s → ok (x + w) = ok (y + w) := by
    intro w hw
    simp only [hokd, AC2.entry_eq_of_col (hB w hw) 1 (by omega)]
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0
    simp only [Nat.add_zero]
    rw [hsib]
    cases hq : par M 0 y with
    | none => simp only [climb_none]; exact trivial
    | some q =>
      have hqy := par0_lt M y q hq
      have hqx := par0_lt M x q (hsib ▸ hq)
      rw [climb_fuel (par0_lt M) ok (x + 1) (y + 1) q (by omega) (by omega)]
      exact corr_refl x y s _
  · obtain ⟨u, hu, hux, huy⟩ := par0_block hB hx.2.1 h0 ht
    rw [hux, huy]
    rw [climb_fuel (par0_lt M) ok (x + t + 1) (x + y + s + 1) (x + u) (by omega) (by omega),
      climb_fuel (par0_lt M) ok (y + t + 1) (x + y + s + 1) (y + u) (by omega) (by omega)]
    exact climb_eqBlock hB hx hsib hok _ u (by omega)

/-- The climb inside equal blocks whose parents `px`, `py` have the same parent, when the test is the same at `px`
and `py` and fails at `px` whenever it fails at the head `x` (as for `P_1` under a bump child): the climb ends at the
same offset or at the same column. -/
theorem climb_eqBlock_up {M : Mat} {x y s px py : Nat} (hB : EqBlock M x y s) (hx : SubBlock M x s)
    (hpx : par M 0 x = some px) (hpy : par M 0 y = some py) (hpp : par M 0 px = par M 0 py) {ok : Nat → Bool}
    (hok : ∀ w, w < s → ok (x + w) = ok (y + w)) (hpo : ok px = ok py) (hpf : ok x = false → ok px = false) :
    ∀ f w, w < s → AC2.Corr x y s (climb (par M 0) ok f (some (x + w))) (climb (par M 0) ok f (some (y + w)))
  | 0, _, _ => trivial
  | f + 1, w, hw => by
    simp only [climb]
    rw [← hok w hw]
    cases hxw : ok (x + w) with
    | true => exact Or.inr ⟨w, hw, rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, if_false]
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · subst h0
        simp only [Nat.add_zero] at hxw ⊢
        rw [hpx, hpy]
        cases f with
        | zero => trivial
        | succ f =>
          simp only [climb]
          rw [← hpo, hpf hxw]
          simp only [Bool.false_eq_true, if_false]
          rw [hpp]
          exact corr_refl x y s _
      · obtain ⟨u, hu, hux, huy⟩ := par0_block hB hx.2.1 h0 hw
        rw [hux, huy]
        exact climb_eqBlock_up hB hx hpx hpy hpp hok hpo hpf f u (by omega)

/-- **`P_1` inside equal blocks under parents with equal columns and the same parent**, when the head has the row-1
entry of its parent (bump subtrees: `x`, `y` are bump children of `px`, `py`). -/
theorem par1_eqBlock_up {M : Mat} {x y s t px py : Nat} (hB : EqBlock M x y s) (hx : SubBlock M x s)
    (hpx : par M 0 x = some px) (hpy : par M 0 y = some py) (hcol : col M px = col M py)
    (hpp : par M 0 px = par M 0 py) (he1 : entry M 1 x = entry M 1 px) (ht : t < s) :
    AC2.Corr x y s (par M 1 (x + t)) (par M 1 (y + t)) := by
  have hp1 : ∀ n, par M 1 n = climb (par M 0) (fun q => decide (entry M 1 q < entry M 1 n)) (n + 1)
      (par M 0 n) := fun n => rfl
  have he1t : entry M 1 (x + t) = entry M 1 (y + t) := AC2.entry_eq_of_col (hB t ht) 1 (by omega)
  have hpe : entry M 1 px = entry M 1 py := AC2.entry_eq_of_col hcol 1 (by omega)
  rw [hp1, hp1, ← he1t]
  set ok : Nat → Bool := fun q => decide (entry M 1 q < entry M 1 (x + t)) with hokd
  have hok : ∀ w, w < s → ok (x + w) = ok (y + w) := by
    intro w hw
    simp only [hokd, AC2.entry_eq_of_col (hB w hw) 1 (by omega)]
  have hpo : ok px = ok py := by simp only [hokd, hpe]
  have hpf : ok x = false → ok px = false := by
    intro h; simp only [hokd] at h ⊢; rw [← he1]; exact h
  have hpxl := par0_lt M x px hpx
  have hpyl := par0_lt M y py hpy
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0
    simp only [Nat.add_zero] at hok hpf ⊢
    rw [hpx, hpy]
    have hf : ok px = false := by
      simp only [hokd, Nat.add_zero, decide_eq_false_iff_not, he1]; exact Nat.lt_irrefl _
    simp only [climb]
    rw [← hpo, hf]
    simp only [Bool.false_eq_true, if_false]
    rw [hpp]
    cases hq : par M 0 py with
    | none => simp only [climb_none]; exact trivial
    | some g =>
      have hgy := par0_lt M py g hq
      have hgx := par0_lt M px g (hpp ▸ hq)
      rw [climb_fuel (par0_lt M) ok x y g (by omega) (by omega)]
      exact corr_refl x y s _
  · obtain ⟨u, hu, hux, huy⟩ := par0_block hB hx.2.1 h0 ht
    rw [hux, huy]
    rw [climb_fuel (par0_lt M) ok (x + t + 1) (x + y + s + 1) (x + u) (by omega) (by omega),
      climb_fuel (par0_lt M) ok (y + t + 1) (x + y + s + 1) (y + u) (by omega) (by omega)]
    exact climb_eqBlock_up hB hx hpx hpy hpp hok hpo hpf _ u (by omega)

/-- **Equal bump subtrees are copies, up to the upgrades**: the fields `lenx`, `leny`, `col`, `ch`, `p1` of `SubCopy`
come from the blocks; `upg` and `isUpg` are the hypotheses left. -/
theorem subCopy_of_block {M : Mat} {x y s px py : Nat} (hB : EqBlock M x y s) (hx : SubBlock M x s)
    (hy : SubBlock M y s) (hpx : par M 0 x = some px) (hpy : par M 0 y = some py) (hcol : col M px = col M py)
    (hpp : par M 0 px = par M 0 py) (he1 : entry M 1 x = entry M 1 px)
    (hiu : ∀ t, t < s → isUpg M (x + t) = isUpg M (y + t))
    (hupg : ∀ t, t < s → AC2.Corr x y s (upg M (x + t)) (upg M (y + t))) : AC2.SubCopy M x y s where
  lenx := hx.1
  leny := hy.1
  col := hB
  ch := fun _ ht => children_eqBlock hB hx hy ht
  isUpg := hiu
  p1 := fun _ ht => par1_eqBlock_up hB hx hpx hpy hcol hpp he1 ht
  upg := hupg

/-- A common row-0 ancestor of `x + t` and `y + t` (disjoint blocks, `[x, x + s)` a subtree block) is before `x`. -/
theorem anc_before_block {M : Mat} {x y s t i : Nat} (hx : SubBlock M x s) (hdis : x + s ≤ y ∨ y + s ≤ x)
    (ht : t < s) (hyl : y + s ≤ M.length) (hax : Anc0 M i (x + t)) (hay : Anc0 M i (y + t)) : i < x := by
  by_contra hc
  have hix := hax.le
  have hiy := hay.le
  rcases hdis with h | h
  · have h1 := anc0_interval hay (x + s) (by omega) (by omega)
    have h2 := hx.2.2 (by omega)
    have h3 : entry M 0 x ≤ entry M 0 i := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hc) with h4 | h4
      · rw [h4]
      · have := hx.2.1 (i - x) (by omega) (by omega)
        rw [show x + (i - x) = i by omega] at this
        exact Nat.le_of_lt this
    omega
  · omega

/-- **The same `P_1` of the two blocks is before both** (the strong form of `Corr` needed for `upg`). -/
theorem par1_same_before {M : Mat} {x y s t i : Nat} (hx : SubBlock M x s) (hy : SubBlock M y s)
    (hdis : x + s ≤ y ∨ y + s ≤ x) (ht : t < s) (hpx : par M 1 (x + t) = some i)
    (hpy : par M 1 (y + t) = some i) : i < x ∧ i < y :=
  ⟨anc_before_block hx hdis ht hy.1 (anc0_of_par M 1 i _ hpx) (anc0_of_par M 1 i _ hpy),
    anc_before_block hy (hdis.symm) ht hx.1 (anc0_of_par M 1 i _ hpy) (anc0_of_par M 1 i _ hpx)⟩

end Ytosk
