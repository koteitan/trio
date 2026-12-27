import Inverse.Third

/-! # Parent and upgrade relations in the copies ending in a row-two expansion -/
namespace Ytosk.Inverse.Third
open T Relation
variable {M : Mat} {k m j q i p t : Nat}

theorem start_succ (k j : Nat) : start k (j+1) = start k j + span k := Nat.succ_mul _ _
@[simp] theorem start_zero (k : Nat) : start k 0 = 0 := Nat.zero_mul _
theorem increasing (k : Nat) : StrictMono (start k) :=
  strictMono_nat_of_lt_succ fun j => by rw [start_succ]; unfold span; omega

def offset (p i : Nat) := p + (3*i+1)

structure Block (M : Mat) (k p j : Nat) : Prop where
  len : p+span k ≤ M.length
  root : col M p = (j*2,j,0)
  part : ∀ q, 0 < q → q < span k →
    col M (p+q) = ((q-1)%3+1+j*2,j+1,if (q-1)%3=2 then 0 else 1)
  edge : p+span k < M.length → col M (p+span k) = (2+j*2,j+1,0)
  beyond : ∀ t, p+span k < t → t < M.length → 2+j*2 < entry M 0 t

namespace Pattern

theorem locate (h : Pattern M k m) (ht : t < M.length) :
    ∃ j < m, ∃ q < span k, t = start k j + q := by
  have hp : 0 < span k := by unfold span; omega
  refine ⟨t / span k,(Nat.div_lt_iff_lt_mul hp).mpr (by rw [h.len] at ht; exact ht),t % span k,
    Nat.mod_lt _ hp,?_⟩
  rw [start,Nat.mul_comm,Nat.div_add_mod]

theorem head (h : Pattern M k m) (hj : j < m) : col M (start k j) = (j*2,j,0) := by
  simpa [bcol] using h.atCol j hj 0 (by unfold span; omega)

theorem block (h : Pattern M k m) (hj : j < m) : Block M k (start k j) j := by
  refine ⟨by rw [h.len,← start_succ]; exact (increasing k).monotone hj,
    h.head hj,fun q hp hq => ?_,?_,?_⟩
  · rw [h.atCol j hj q hq]; simp [bcol,hp.ne',Nat.add_comm 1 j]
  · rw [← start_succ,h.len]
    intro ht
    rw [h.head ((increasing k).lt_iff_lt.mp ht)]; congr 1; omega
  rw [← start_succ]
  intro t ht hl
  obtain ⟨l,hl',q,hq,rfl⟩ := h.locate hl
  have hle : j+1 ≤ l := by
    by_contra! he
    have := (increasing k).monotone (show l+1 ≤ j+1 by omega)
    rw [start_succ k l] at this
    omega
  rw [e0_of_col (h.atCol l hl' q hq)]
  by_cases hz : q = 0
  · subst q
    have := (increasing k).lt_iff_lt.mp (show start k (j+1) < start k l by omega)
    simp [bcol]; omega
  simp [bcol,hz]; omega

theorem atomic (h : Pattern M k m) (hm : 0 < m) : Forest.Atomic M := by
  refine ⟨List.length_pos_iff.mp (by rw [h.len,← start_zero k]; exact increasing k hm),?_⟩
  intro t ht hl
  obtain ⟨j,hj,q,hq,rfl⟩ := h.locate hl
  rw [e0_of_col (h.atCol j hj q hq)]
  by_cases hz : q = 0
  · have hj' : j ≠ 0 := by intro he; simp [hz,he] at ht
    simp [bcol,hz]; omega
  simp [bcol,hz]

end Pattern

namespace Block

variable (b : Block M k p j)
include b

theorem inside (hq : q < span k) : p+q < M.length := by have := b.len; omega

theorem root_lt : p < M.length := by have := b.len; unfold span at this; omega

theorem row (hp : 0 < q) (hq : q ≤ span k) (hl : p+q < M.length) :
    entry M 1 (p+q) = j+1 := by
  rcases hq.eq_or_lt with rfl|hq
  · exact e1_of_col (b.edge hl)
  · exact e1_of_col (b.part q hp hq)

theorem up (hp : 0 < q) (hq : q ≤ span k) (hl : p+q < M.length) :
    entry M 0 (p+q) = (q-1)%3+1+j*2 := by
  rcases hq.eq_or_lt with rfl|hq
  · rw [e0_of_col (b.edge hl)]; unfold span; omega
  · exact e0_of_col (b.part q hp hq)

theorem parent (hp : 0 < q) (hq : q ≤ span k) (hl : p+q < M.length) :
    par M 0 (p+q) = some (if (q-1)%3=0 then p else p+q-1) := by
  rw [par0_spec]
  have he := b.up hp hq hl
  split
  · refine ⟨by omega,by rw [e0_of_col b.root]; omega,?_⟩
    intro t ht hq'
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ht.le
    rw [b.up (q := r) (by omega) (by omega) (by omega)]; omega
  · refine ⟨by omega,?_,fun t ht ht' => by omega⟩
    rw [show p+q-1 = p+(q-1) by omega,b.up (by omega) (by omega) (by omega)]
    omega

theorem ancestor : ∀ {q}, q ≤ span k → p+q < M.length → Anc0 M p (p+q)
  | 0,_,_ => .refl _
  | q+1,hq,hl => by
    have he := b.parent (by omega : 0 < q+1) hq hl
    split at he
    · exact .step he (.refl _)
    · rw [show p+(q+1)-1 = p+q by omega] at he
      exact .step he (ancestor (q := q) (by omega) (by omega))

theorem parOne (hp : 0 < q) (hq : q ≤ span k) (hl : p+q < M.length) :
    par M 1 (p+q) = some p := by
  rw [par1_iff _ hl]
  refine ⟨b.root_lt,hl,by omega,?_,⟨b.root_lt,hl,rtg0_of_anc0 (b.ancestor hq hl) hl⟩,?_⟩
  · rw [← entry_eq,← entry_eq,e1_of_col b.root,b.row hp hq hl]; omega
  intro t ht
  obtain ⟨ht,htl,_,hr⟩ := ht
  have hle : t ≤ p+q := by
    clear ht htl hl hp hq
    generalize p+q = u at hr ⊢
    induction hr with
    | refl => exact le_rfl
    | tail _ he ih => exact ih.trans he.2.2.1.le
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ht.le
  rw [← entry_eq,← entry_eq,b.row hp hq hl,b.row (by omega) (by omega) htl]


theorem zone (hp : p ≤ i) (hi : i < p+span k) (hc : t < M.length)
    (ht : par M 0 t = some i) : p < t ∧ t ≤ p+span k := by
  obtain ⟨h,_,h'⟩ := (par0_spec _).mp ht
  refine ⟨by omega,?_⟩
  by_contra! hh
  have := h' _ hi hh
  rw [e0_of_col (b.edge (by omega))] at this
  exact (b.beyond t hh hc).not_ge this

theorem roots : children M p = (List.range (k+1)).map (offset p) := by
  apply children_eq_of
  · rw [List.pairwise_map]
    exact (List.pairwise_lt_range).imp fun h => by unfold offset; omega
  intro c
  rw [List.mem_map]
  constructor
  · rintro ⟨hl,hc⟩
    obtain ⟨hp,hu⟩ := b.zone le_rfl (by unfold span; omega) hl hc
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hp.le
    rw [b.parent (by omega) (by omega) hl] at hc
    refine ⟨(q-1)/3,List.mem_range.mpr ?_,?_⟩
    · unfold span at hu; omega
    unfold offset
    split at hc <;> simp at hc <;> omega
  · rintro ⟨i,hi,rfl⟩
    have := List.mem_range.mp hi
    have he : 3*i+1 < span k := by unfold span; omega
    refine ⟨b.inside he,?_⟩
    rw [offset,b.parent (by omega) he.le (b.inside he),if_pos (by omega)]

theorem kids (hi : i ≤ k) :
    children M (offset p i) =
      if offset p i + 1 < M.length then [offset p i + 1] else [] := by
  apply children_eq_of (by split <;> simp)
  intro t
  unfold offset
  constructor
  · rintro ⟨ht,hp⟩
    obtain ⟨h₁,h₂⟩ := b.zone (by omega) (by unfold span; omega) ht hp
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le h₁.le
    rw [b.parent (by omega) (by omega) ht] at hp
    split at hp <;> simp at hp
    rw [if_pos (by omega),List.mem_singleton]; omega
  split
  · rw [List.mem_singleton]; rintro rfl
    rw [Nat.add_assoc,b.parent (by omega) (by unfold span; omega) (by omega),
      if_neg (by omega)]
    exact ⟨by omega,by simp⟩
  simp

theorem kidsB (hi : i < k) :
    children M (offset p i+1) = [offset p i+2] := by
  apply children_eq_of (by simp)
  intro t
  unfold offset
  rw [List.mem_singleton]
  constructor
  · rintro ⟨ht,hp⟩
    obtain ⟨h₁,h₂⟩ := b.zone (by omega) (by unfold span; omega) ht hp
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le h₁.le
    rw [b.parent (by omega) (by omega) ht] at hp
    split at hp <;> simp at hp <;> omega
  rintro rfl
  have := b.len
  unfold span at this
  rw [Nat.add_assoc p _ 2,b.parent (by omega) (by unfold span; omega) (by omega),
    if_neg (by omega)]
  exact ⟨by omega,by simp; omega⟩

theorem kidsD (hi : i < k) : children M (offset p i+2) = [] := by
  apply children_eq_of (by simp)
  intro t
  simp only [List.not_mem_nil,iff_false]
  rintro ⟨ht,hp⟩
  unfold offset at hp
  obtain ⟨h₁,h₂⟩ := b.zone (by omega) (by unfold span; omega) ht hp
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le h₁.le
  rw [b.parent (by omega) (by omega) ht] at hp
  split at hp <;> simp at hp <;> omega

theorem acol (hi : i ≤ k) : col M (offset p i) = (1+j*2,j+1,1) := by
  rw [offset,b.part _ (by omega) (by unfold span; omega),
    show (3*i+1-1)%3=0 by omega]; rfl

theorem bcol' (hi : i < k) : col M (offset p i+1) = (2+j*2,j+1,1) := by
  rw [offset,Nat.add_assoc p,b.part _ (by omega) (by unfold span; omega),
    show (3*i+1+1-1)%3=1 by omega]; rfl

theorem dcol (hi : i < k) : col M (offset p i+2) = (3+j*2,j+1,0) := by
  rw [offset,Nat.add_assoc p,b.part _ (by omega) (by unfold span; omega),
    show (3*i+1+2-1)%3=2 by omega]; rfl

theorem bumpA (hi : i < k) : col M (offset p i+1) = bump M (offset p i) := by
  rw [b.bcol' hi,bump,e0_of_col (b.acol hi.le),e1_of_col (b.acol hi.le)]
  congr 1; omega

theorem limit (hi : i ≤ k) : offset p i < M.length :=
  b.inside (by unfold span; omega : 3*i+1 < span k)

theorem parentA (hi : i ≤ k) : par M 1 (offset p i) = some p :=
  b.parOne (by omega : 0 < 3*i+1) (by unfold span; omega) (b.limit hi)


theorem upgradeD (hi : i < k) : upg M (offset p i+2) = some (offset p (i+1)) := by
  have hl := b.limit (show i+1 ≤ k by omega)
  have he : offset p i+2+1 = offset p (i+1) := by unfold offset; omega
  have hp : par M 1 (offset p i+2) = some p := by
    rw [offset,Nat.add_assoc p]
    apply b.parOne (by omega) (by unfold span; omega)
    unfold offset at *; omega
  rw [upg,he,e1_of_col (b.dcol hi),e2_of_col (b.dcol hi),if_neg (by omega),hp]
  simp only [e0_of_col b.root,e2_of_col b.root]
  rw [if_pos ⟨b.parentA (show i+1 ≤ k from hi),by rw [b.acol (show i+1 ≤ k from hi)]; simp [Nat.add_comm]⟩]

omit b in
theorem endpoint (p k : Nat) : offset p k + 1 = p+span k := by unfold offset span; omega

theorem upgradeEdge (hl : p+span k < M.length) (hx : p+span k+1 < M.length)
    (hc : col M (p+span k+1) = (1+(j+1)*2,j+2,1)) :
    upg M (p+span k) = some (offset p k) := by
  have hp := b.parOne (q := span k) (by unfold span; omega) le_rfl hl
  have hq : par M 0 (p+span k) = some (offset p k) := by
    rw [b.parent (by unfold span; omega) le_rfl hl,if_neg (by unfold span; omega)]
    unfold offset span; congr 1
  rw [upg,e1_of_col (b.edge hl),e2_of_col (b.edge hl),if_neg (by omega),hp]
  simp only [hc,e0_of_col b.root,e2_of_col b.root]
  rw [if_neg (by simp),hq,climb]
  simp [b.parentA le_rfl,b.acol le_rfl,e0_of_col (b.acol le_rfl),e0_of_col hc,
    Nat.add_comm 1 (j*2)]
  omega

theorem upgraded (hi : i < k) : isUpg M (offset p (i+1)) = true := by
  rw [isUpg,List.any_eq_true]
  have := b.limit (Nat.succ_le_of_lt hi)
  refine ⟨offset p i+2,List.mem_range.mpr ?_,by simp [b.upgradeD hi]⟩
  unfold offset at *; omega

end Block

namespace Pattern
variable (h : Pattern M k m)
include h

theorem edge (hj : j+1 < m) :
    upg M (start k (j+1)) = some (offset (start k j) k) := by
  have b := h.block hj
  rw [start_succ]
  apply (h.block (by omega : j < m)).upgradeEdge
  · rw [← start_succ]; exact b.root_lt
  · rw [← start_succ]; exact b.limit (Nat.zero_le _)
  · rw [← start_succ]; exact b.acol (Nat.zero_le _)

theorem targets (ht : t < M.length) (hu : upg M t = some i) :
    ∃ l < m, ∃ a ≤ k, i = offset (start k l) a ∧ (0 < a ∨ (a = k ∧ l+1 < m)) := by
  have ht' : 0 < t := by
    by_contra! he
    have hm : 0 < m := by by_contra! hz; simp [show m = 0 by omega,h.len] at ht
    have hh := h.head hm
    rw [start_zero] at hh
    rw [show t = 0 by omega,upg,if_pos (.inl (e1_of_col hh))] at hu; contradiction
  obtain ⟨l,hl,q,hq,hv⟩ := h.locate (show t-1 < M.length by omega)
  have b := h.block hl
  have he : t = start k l + (q+1) := by omega
  refine ⟨l,hl,?_⟩
  by_cases hz : q+1 = span k
  · have ht'' : t = start k (l+1) := by rw [start_succ,he,hz]
    rw [ht'',h.len] at ht
    have hs := (increasing k).lt_iff_lt.mp ht
    rw [ht'',h.edge hs] at hu
    exact ⟨k,le_rfl,(Option.some.inj hu).symm,.inr ⟨rfl,hs⟩⟩
  have hd : q%3 = 2 := by
    by_contra hn
    have hd : entry M 2 t = 1 := by
      rw [he,e2_of_col (b.part _ (by omega) (by omega))]
      simp [hn]
    rw [upg,if_pos (.inr (.inl hd))] at hu; contradiction
  have hh : q/3 < k := by unfold span at hq; omega
  rw [show t = offset (start k l) (q/3)+2 by unfold offset; omega,b.upgradeD hh] at hu
  exact ⟨q/3+1,hh,(Option.some.inj hu).symm,.inl (by omega)⟩


theorem clearRoot (hj : j < m) : isUpg M (start k j) ≠ true := by
  rw [ne_eq,isUpg,List.any_eq_true]
  rintro ⟨t,ht,hu⟩
  obtain ⟨l,hl,a,ha,he,_⟩ := h.targets (List.mem_range.mp ht)
    (show upg M t = some (start k j) by simpa using hu)
  have hc := h.head hj
  rw [he,(h.block hl).acol ha] at hc
  simp at hc

theorem clearFirst (hj : j < m) (hn : 0 < k ∨ j+1 = m) :
    isUpg M (offset (start k j) 0) ≠ true := by
  rw [ne_eq,isUpg,List.any_eq_true]
  rintro ⟨t,ht,hu⟩
  obtain ⟨l,hl,a,ha,he,hp⟩ := h.targets (List.mem_range.mp ht)
    (show upg M t = some (offset (start k j) 0) by simpa using hu)
  have hc := (h.block hj).acol (Nat.zero_le k)
  rw [he,(h.block hl).acol ha] at hc
  simp at hc
  have : l = j := by omega
  subst l
  unfold offset at he; omega

end Pattern

#print axioms Pattern.clearFirst
#print axioms Block.roots
end Ytosk.Inverse.Third
