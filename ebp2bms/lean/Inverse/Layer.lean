import Inverse.Bands

/-! # The first and last columns of a copy and its attached forests -/
namespace Ytosk.Inverse.Layers
open T Relation Groups
open Third (offset span)
variable {M : Mat} {k m j q i p t a : Nat} {L : List (Mat × T)} {ρ : Valn}

def size (k : Nat) (L : List (Mat × T)) := span k + (pieces L).length
def start (k : Nat) (L : List (Mat × T)) (j : Nat) := j * size k L
theorem start_succ (k : Nat) (L : List (Mat × T)) (j : Nat) :
    start k L (j+1) = start k L j + size k L := Nat.succ_mul _ _
@[simp] theorem start_zero (k : Nat) (L : List (Mat × T)) : start k L 0 = 0 := Nat.zero_mul _
theorem increasing (k : Nat) (L : List (Mat × T)) : StrictMono (start k L) :=
  strictMono_nat_of_lt_succ fun j => by rw [start_succ]; unfold size span; omega

structure Layer (M : Mat) (k p j : Nat) (L : List (Mat × T)) (ρ : Valn) : Prop where
  len : p+size k L ≤ M.length
  root : col M p = (j*2,j,0)
  part : ∀ q, 0 < q → q < span k →
    col M (p+q) = ((q-1)%3+1+j*2,j+1,if (q-1)%3=2 then 0 else 1)
  view : BandView M (p+span k) (2+j*2) (j+1) L ρ
  edge : p+size k L < M.length → col M (p+size k L) = (2+j*2,j+1,0)
  beyond : ∀ t, p+size k L < t → t < M.length → 2+j*2 < entry M 0 t

namespace Layer
variable (b : Layer M k p j L ρ)
include b

theorem mark : p+span k ≤ M.length := by have := b.len; unfold size at this; omega

theorem pre : Third.Block (M.take (p+span k)) k p j := by
  have h := b.mark
  refine ⟨by simp; omega,?_,?_,by simp,?_⟩
  · rw [col_take _ (by unfold span; omega),b.root]
  · intro q hp hq; rw [col_take _ (by omega),b.part _ hp hq]
  intro t h₁ h₂; simp at h₂; omega

theorem root_lt : p < M.length := by have := b.mark; unfold span at this; omega

theorem limit (hi : i ≤ k) : offset p i < M.length := by
  have := b.mark; unfold span at this; unfold offset; omega

theorem acol (hi : i ≤ k) : col M (offset p i) = (1+j*2,j+1,1) := by
  rw [← col_take _ (by unfold offset span; omega : offset p i < p+span k),b.pre.acol hi]

theorem dcol (hi : i < k) : col M (offset p i+2) = (3+j*2,j+1,0) := by
  rw [← col_take _ (by unfold offset span; omega : offset p i+2 < p+span k),b.pre.dcol hi]

theorem parentA (hi : i ≤ k) : par M 1 (offset p i) = some p := by
  rw [← par_take _ _ _ (by unfold offset span; omega : offset p i < p+span k),b.pre.parentA hi]

theorem bumpA (hi : i < k) : col M (offset p i+1) = bump M (offset p i) := by
  rw [← col_take _ (by unfold offset span; omega : offset p i+1 < p+span k),
    ← bump_take _ (by unfold offset span; omega : offset p i < p+span k),b.pre.bumpA hi]

theorem parOne (hp : 0 < q) (hq : q < span k) : par M 1 (p+q) = some p := by
  rw [← par_take _ _ _ (by omega : p+q < p+span k)]
  exact b.pre.parOne hp hq.le (b.pre.inside hq)

theorem past (ht : p+span k ≤ t) (hl : t < M.length) : 2+j*2 ≤ entry M 0 t := by
  rcases lt_trichotomy t (p+size k L) with h|rfl|h
  · exact b.view.past t ht (by unfold size at h; omega)
  · exact (e0_of_col (b.edge hl)).symm.le
  exact (b.beyond _ h hl).le

theorem kids_before (hi : i < offset p k) :
    children M i = children (M.take (p+span k)) i := by
  rw [children_take,eq_comm,List.filter_eq_self]
  intro t ht
  obtain ⟨hl,hp⟩ := mem_children_iff.mp ht
  apply decide_eq_true
  by_contra he
  have hh := b.past (le_of_not_gt he) hl
  have := ((par0_spec M).mp hp).2.2 _ hi (by rw [← Third.Block.endpoint] at he; omega)
  rw [e0_of_col (b.acol le_rfl)] at this; omega

theorem roots : children M p = (List.range (k+1)).map (offset p) := by
  rw [b.kids_before (by unfold offset; omega : p < offset p k),b.pre.roots]

theorem kids (hi : i < k) : children M (offset p i) = [offset p i+1] := by
  rw [b.kids_before (by unfold offset; omega : offset p i < offset p k),b.pre.kids hi.le,
    if_pos (by rw [List.length_take]; have := b.mark; unfold span at *; unfold offset; omega)]

theorem kidsB (hi : i < k) : children M (offset p i+1) = [offset p i+2] := by
  rw [b.kids_before (by unfold offset; omega : offset p i+1 < offset p k),b.pre.kidsB hi]

theorem kidsD (hi : i < k) : children M (offset p i+2) = [] := by
  rw [b.kids_before (by unfold offset; omega : offset p i+2 < offset p k),b.pre.kidsD hi]

theorem upgradeD (hi : i < k) : upg M (offset p i+2) = some (offset p (i+1)) := by
  rw [← upg_take _ (by unfold span offset; omega : offset p i+2+1 < p+span k),b.pre.upgradeD hi]

theorem upgraded (hi : i < k) : isUpg M (offset p (i+1)) = true := by
  rw [isUpg,List.any_eq_true]
  have := b.limit (Nat.succ_le_of_lt hi)
  refine ⟨offset p i+2,List.mem_range.mpr ?_,by simp [b.upgradeD hi]⟩
  unfold offset at *; omega

theorem parent_last (ht : p+span k ≤ t) (hl : t < M.length) :
    par M 0 t = some (offset p k) ↔ entry M 0 t = 2+j*2 := by
  rw [par0_spec,e0_of_col (b.acol le_rfl)]
  constructor
  · rintro ⟨_,hg,hs⟩
    have hv := b.past ht hl
    rcases ht.eq_or_lt with rfl|h
    · by_cases he : (pieces L).length = 0
      · have hh : p+span k = p+size k L := by simp [size,he]
        rw [hh,e0_of_col (b.edge (by omega))]
      have hb : p+span k ∈ starts (p+span k) L := by
        cases L with
        | nil => contradiction
        | cons a L => simp [starts]
      exact e0_of_col (b.view.cols _ hb)
    have hh := hs (p+span k) (by rw [← Third.Block.endpoint]; omega) h
    by_cases he : (pieces L).length = 0
    · have hh' : p+span k = p+size k L := by simp [size,he]
      rw [hh',e0_of_col (b.edge (by omega))] at hh; omega
    have hb : p+span k ∈ starts (p+span k) L := by
      cases L with
      | nil => contradiction
      | cons a L => simp [starts]
    rw [e0_of_col (b.view.cols _ hb)] at hh; omega
  intro he
  rw [he]
  rw [← Third.Block.endpoint] at ht
  exact ⟨by omega,by omega,fun i hi hi' => b.past (by rw [← Third.Block.endpoint]; omega) (by omega)⟩

theorem extra_one (ht : p+span k ≤ t) (hl : t < M.length)
    (h0 : entry M 0 t = 2+j*2) (h1 : entry M 1 t = j+1) : par M 1 t = some p := by
  have hp : par M 0 (offset p k) = some p := by
    rw [← par_take _ _ _ (by unfold offset span; omega : offset p k < p+span k),
      offset,b.pre.parent (by omega) (by unfold span; omega)
        (b.pre.limit le_rfl),if_pos (by omega)]
  have hh := (b.parent_last ht hl).mpr h0
  rw [par,hh,climb,h1,e1_of_col (b.acol le_rfl),if_neg (by simp),hp]
  cases t with
  | zero => unfold span at ht; omega
  | succ => rw [climb,e1_of_col b.root,if_pos (by simp)]

theorem last_kids :
    children M (offset p k) = starts (p+span k) L ++
      (if p+size k L < M.length then [p+size k L] else []) := by
  have hv := b.len
  apply children_eq_of
  · rw [List.pairwise_append]
    refine ⟨ordered ..,by split <;> simp,?_⟩
    intro i hi t ht
    have hh := (b.view.hits i).mp hi
    split at ht
    · simp at ht; unfold size at *; omega
    contradiction
  intro t
  rw [List.mem_append,b.view.hits]
  constructor
  · rintro ⟨hl,hp⟩
    have ht := par_lt _ _ _ _ hp
    have ht' : p+span k ≤ t := by rw [← Third.Block.endpoint]; omega
    have hh := (b.parent_last ht' hl).mp hp
    rcases lt_trichotomy t (p+size k L) with h|rfl|h
    · exact .inl ⟨ht',by unfold size at h; omega,hh⟩
    · exact .inr (by simp [hl])
    exact ((b.beyond _ h hl).ne' hh).elim
  rintro (⟨ht,hl,he⟩|hh)
  · have hg : t < M.length := by unfold size at *; omega
    exact ⟨hg,(b.parent_last ht hg).mpr he⟩
  split at hh
  · rename_i hl
    obtain rfl := List.mem_singleton.mp hh
    exact ⟨hl,(b.parent_last (by unfold size; omega) hl).mpr (e0_of_col (b.edge hl))⟩
  contradiction

theorem bump (hi : i ∈ starts (p+span k) L) : col M i = Ytosk.bump M (offset p k) := by
  rw [b.view.cols i hi,Ytosk.bump,e0_of_col (b.acol le_rfl),e1_of_col (b.acol le_rfl)]
  congr 1; omega

theorem upgradeEdge (hl : p+size k L < M.length) (hx : p+size k L+1 < M.length)
    (hc : col M (p+size k L+1) = (1+(j+1)*2,j+2,1)) :
    upg M (p+size k L) = some (offset p k) := by
  have hp := b.extra_one (by unfold size; omega) hl (e0_of_col (b.edge hl)) (e1_of_col (b.edge hl))
  have hq := (b.parent_last (by unfold size; omega) hl).mpr (e0_of_col (b.edge hl))
  rw [upg,e1_of_col (b.edge hl),e2_of_col (b.edge hl),if_neg (by omega),hp]
  simp only [e0_of_col b.root,e2_of_col b.root]
  rw [if_neg (by simp [hc]),hq,climb]
  simp [b.parentA le_rfl,b.acol le_rfl,e0_of_col (b.acol le_rfl),e0_of_col hc,
    Nat.add_comm 1 (j*2)]
  omega

end Layer

#print axioms Layer.last_kids
#print axioms Layer.upgradeEdge
end Ytosk.Inverse.Layers
