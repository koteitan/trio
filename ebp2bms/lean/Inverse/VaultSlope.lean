import Inverse.VaultIncline

/-! # Row-zero children in one copy, including the extra sibling at its right -/
namespace Ytosk.Inverse.Incline
open T Relation Groups Forest
open Third (offset span)
open Layers (start unit start_succ increasing start_zero)
open Principal (standard)
variable {M N : Mat} {k m j q i p t a r d : Nat} {L : List (Mat × T)} {ρ : Valn}

structure Panel (M : Mat) (k p j : Nat) (L : List (Mat × T)) (ρ : Valn) : Prop where
  len : p+Layers.size k L ≤ M.length
  root : col M p = (j,j,0)
  part : ∀ q, 0 < q → q < span k →
    col M (p+q) = ((q-1)%3+1+j,j+1,if (q-1)%3=2 then 0 else 1)
  view : BandView M (p+span k) (2+j) (j+1) L ρ
  edge : p+Layers.size k L < M.length → entry M 0 (p+Layers.size k L) = j+1
  beyond : ∀ t, p+Layers.size k L < t → t < M.length → j+1 < entry M 0 t

namespace Outline
variable (h : Outline M k m L)
include h
theorem block (ht : Sound L) (hc : Cons M ρ) (hj : j < m) :
    Panel M k (start k L j) j L ρ := by
  refine ⟨by rw [h.len,← start_succ]; exact (increasing _ _).monotone hj,
    h.head hj,fun q hp hq => ?_,h.view ht hc hj,?_,?_⟩
  · rw [h.front j hj q hq]; simp [bcol,hp.ne',Nat.add_comm 1 j]
  · rw [← start_succ,h.len]
    intro hi
    exact e0_of_col (h.head ((increasing _ _).lt_iff_lt.mp hi))
  rw [← start_succ]
  intro t ht' hl
  obtain ⟨l,hl',q,hq,rfl⟩ := h.locate hl
  have hle : j+1 ≤ l := by
    by_contra! he
    have := (increasing k L).monotone (show l+1 ≤ j+1 by omega)
    rw [start_succ k L l] at this
    omega
  rcases Nat.eq_zero_or_pos q with rfl|hp
  · rw [Nat.add_zero (start k L l),e0_of_col (h.head hl')]
    have := (increasing k L).lt_iff_lt.mp (show start k L (j+1) < start k L l by omega)
    omega
  have := h.positive ht hc hl' hp hq; omega


end Outline

namespace Panel
variable (b : Panel M k p j L ρ)
include b
theorem mark : p+span k ≤ M.length := by have := b.len; unfold Layers.size at this; omega

theorem pre : Strip.Block (M.take (offset p k)) k p j := by
  have h := b.mark
  have hu : offset p k = p+Strip.span k := rfl
  refine ⟨by simp [hu];unfold span Strip.span at *;omega,?_,?_,?_,?_⟩
  · rw [col_take _ (by unfold offset; omega),b.root]
  · intro q hp hq; rw [col_take _ (by omega),b.part _ hp (by unfold Strip.span at hq;unfold span;omega)]
  · simp [hu]
  intro t h₁ h₂; simp [hu] at h₂; omega

theorem root_lt : p < M.length := by have := b.mark; unfold span at this; omega
theorem limit (hi : i ≤ k) : offset p i < M.length := by
  have := b.mark; unfold span at this; unfold offset; omega

theorem acol (hi : i ≤ k) : col M (offset p i) = (1+j,j+1,1) := by
  rw [offset,b.part _ (by omega) (by unfold span;omega),show (3*i+1-1)%3=0 by omega];rfl

theorem dcol (hi : i < k) : col M (offset p i+2) = (3+j,j+1,0) := by
  rw [← col_take _ (by unfold offset;omega : offset p i+2 < offset p k),b.pre.dcol hi]

theorem positive {q : Nat} (hp : 0 < q) (hq : q < span k) :
    j+1 ≤ entry M 0 (p+q) := by rw [e0_of_col (b.part _ hp hq)];omega

theorem middle (hi : p < i) (hl : i < p+Layers.size k L) :
    j+1 ≤ entry M 0 i := by
  by_cases ht : i < p+span k
  · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hi.le
    exact b.positive (by omega) (by omega)
  have := b.view.past i (by omega) (by unfold Layers.size at hl;omega);omega

theorem parent (hi : p < i) (hl : i ≤ p+Layers.size k L) (_ht : i < M.length)
    (he : entry M 0 i = j+1) : par M 0 i = some p := by
  rw [par0_spec,he,e0_of_col b.root]
  exact ⟨hi,by omega,fun _ h h' => b.middle h (by omega)⟩

theorem parentA (hi : i ≤ k) : par M 1 (offset p i) = some p := by
  have hp := b.parent (by unfold offset;omega : p < offset p i) (by unfold offset Layers.size span;omega)
    (b.limit hi) (by rw [e0_of_col (b.acol hi)];omega)
  rw [par,hp,climb,e1_of_col b.root,e1_of_col (b.acol hi),if_pos (by simp)]

theorem bumpA (hi : i < k) : col M (offset p i+1) = bump M (offset p i) := by
  rw [← col_take _ (by unfold offset; omega : offset p i+1 < offset p k),
    ← bump_take _ (by unfold offset; omega : offset p i < offset p k),b.pre.bumpA hi]

theorem parentD (hi : i < k) : par M 1 (offset p i+2) = some p := by
  rw [← par_take _ _ _ (by unfold offset;omega : offset p i+2 < offset p k),show offset p i+2 = p+(3*i+1+2) by unfold offset; omega]
  exact b.pre.parOne (by omega) (by unfold Strip.span;omega)
    (by rw [List.length_take];have := b.limit le_rfl;unfold offset at *;omega)

theorem kids_before (hp : p < i) (hi : i < offset p k) :
    children M i = children (M.take (offset p k)) i := by
  rw [children_take,eq_comm,List.filter_eq_self]
  intro t ht
  obtain ⟨hl,hq⟩ := mem_children_iff.mp ht
  apply decide_eq_true
  obtain ⟨_,he,hh⟩ := (par0_spec _).mp hq
  have h := b.middle hp (by unfold Layers.size span;unfold offset at hi;omega)
  by_contra! hn
  rcases hn.eq_or_lt with rfl|hn
  · rw [e0_of_col (b.acol le_rfl)] at he;omega
  have := hh _ hi hn
  rw [e0_of_col (b.acol le_rfl)] at this;omega

theorem kids (hi : i < k) : children M (offset p i) = [offset p i+1] := by
  rw [b.kids_before (by unfold offset;omega) (by unfold offset; omega : offset p i < offset p k),b.pre.kids hi,
    if_pos (by rw [List.length_take]; have := b.mark; unfold span at *; unfold offset; omega)]

theorem kidsB (hi : i < k) : children M (offset p i+1) = [offset p i+2] := by
  rw [b.kids_before (by unfold offset;omega) (by unfold offset; omega : offset p i+1 < offset p k),b.pre.kidsB hi]

theorem kidsD (hi : i < k) : children M (offset p i+2) = [] := by
  rw [b.kids_before (by unfold offset;omega) (by unfold offset; omega : offset p i+2 < offset p k),b.pre.kidsD hi]


theorem upgradeD (hi : i+1 ≤ k) : upg M (offset p i+2) = some (offset p (i+1)) := by
  have hl := b.limit (show i+1 ≤ k by omega)
  have he : offset p i+2+1 = offset p (i+1) := by unfold offset; omega
  have hp := b.parentD (show i < k by omega)
  rw [upg,he,e1_of_col (b.dcol (show i < k by omega)),e2_of_col (b.dcol (show i < k by omega)),if_neg (by omega),hp]
  simp only [e0_of_col b.root,e2_of_col b.root]
  rw [if_pos ⟨b.parentA (show i+1 ≤ k from hi),by rw [b.acol (show i+1 ≤ k from hi)]; simp [Nat.add_comm]⟩]


theorem upgraded (hi : i < k) : isUpg M (offset p (i+1)) = true := by
  rw [isUpg,List.any_eq_true]
  have := b.limit (Nat.succ_le_of_lt hi)
  refine ⟨offset p i+2,List.mem_range.mpr ?_,by simp [b.upgradeD hi]⟩
  unfold offset at *; omega


end Panel
#print axioms Panel.pre
#print axioms Panel.upgraded
end Ytosk.Inverse.Incline

