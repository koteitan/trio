import Inverse.Gaps

/-! # The copies in a fundamental sequence ending at (111) -/
namespace Ytosk.Inverse.Strip
open T Relation Groups Markers
open Third (offset)
variable {M : Mat} {k m j q i p t : Nat} {ρ : Valn}

def span (k : Nat) := 3*k+1
def start (k j : Nat) := j * span k

theorem stem_eq (k : Nat) : stem k = Mlen (span k + 1) := by
  rw [stem,show width k-1 = span k+1 by unfold width span; omega]
theorem expanded (k m : Nat) :
    expand (stem k) m = TRIO.gexp (Mlen (span k+1)) 0 (span k) 1 1 m := by
  rw [stem_eq]
  let L := span k
  have hl : 1 ≤ L := by unfold L span; omega
  have hc : col (Mlen (L+1)) L = (1,1,1) := by
    rw [Mlen_col (by omega)]; simp [bcol,show L ≠ 0 by omega,
      show (L-1)%3 = 0 by unfold L span; omega]
  have hz : col (Mlen (L+1)) 0 = (0,0,0) := Mlen_col (by omega)
  have he : (Mlen (L+1)).length - 1 = L := by simp
  have ht : TRIO.srow (Mlen (L+1)) ((Mlen (L+1)).length - 1) = 2 := by
    rw [he]; unfold TRIO.srow; rw [← entry_eq,e2_of_col hc]; rfl
  have hp : par (Mlen (L+1)) (TRIO.srow (Mlen (L+1)) ((Mlen (L+1)).length - 1))
      ((Mlen (L+1)).length - 1) = some 0 := by
    rw [ht,he,par,Mlen_par1 (by omega) (by omega),climb,e2_of_col hz,e2_of_col hc]; rfl
  rw [expand_eq_gexp _ m (by simp; omega) (fun h => by
    have := h.1; rw [he,← entry_eq,e0_of_col hc] at this; contradiction) hp,ht,he]
  simp only [← entry_eq,e0_of_col hc,e1_of_col hc,e0_of_col hz,e1_of_col hz]
  rfl

structure Pattern (M : Mat) (k m : Nat) : Prop where
  len : M.length = start k m
  atCol : ∀ j < m, ∀ q < span k, col M (start k j + q) =
    ((bcol q).1 + j,(bcol q).2.1 + j,(bcol q).2.2)

theorem pattern (k m : Nat) : Pattern (expand (stem k) m) k m := by
  rw [expanded]
  have hl : 0 + span k + 1 = (Mlen (span k+1)).length := by simp
  constructor
  · rw [TRIO.gexp_length hl,Nat.zero_add]; rfl
  intro j hj q hq
  have h : TRIO.le1 (Mlen (span k+1)) 0 q := by
    rcases Nat.eq_zero_or_pos q with rfl|hp
    · exact TRIO.le1_refl (by simp)
    have hq' : q < (Mlen (span k+1)).length := by simp; omega
    exact ⟨by simp,hq',.single ((par1_iff _ hq').mp (Mlen_par1 (by omega) hp))⟩
  have he := TRIO.gexp_getD_mir (d0 := 1) (d1 := 1) hl hj hq
  have h' : TRIO.le1 (Mlen (span k+1)) 0 (0+q) := by rwa [Nat.zero_add]
  rw [if_pos h'] at he
  simp only [Nat.zero_add,Nat.mul_one,← entry_eq] at he
  rw [e0_of_col (Mlen_col (by omega : q < span k+1)),
    e1_of_col (Mlen_col (by omega : q < span k+1)),
    e2_of_col (Mlen_col (by omega : q < span k+1))] at he
  exact he

theorem start_succ (k j : Nat) : start k (j+1) = start k j + span k := Nat.succ_mul _ _
@[simp] theorem start_zero (k : Nat) : start k 0 = 0 := Nat.zero_mul _
theorem increasing (k : Nat) : StrictMono (start k) :=
  strictMono_nat_of_lt_succ fun j => by rw [start_succ]; unfold span; omega

structure Block (M : Mat) (k p j : Nat) : Prop where
  len : p+span k ≤ M.length
  root : col M p = (j,j,0)
  part : ∀ q, 0 < q → q < span k →
    col M (p+q) = ((q-1)%3+1+j,j+1,if (q-1)%3=2 then 0 else 1)
  edge : p+span k < M.length → col M (p+span k) = (1+j,j+1,0)
  beyond : ∀ t, p+span k < t → t < M.length → 1+j < entry M 0 t

namespace Pattern

theorem locate (h : Pattern M k m) (ht : t < M.length) :
    ∃ j < m, ∃ q < span k, t = start k j + q := by
  have hp : 0 < span k := by unfold span; omega
  refine ⟨t / span k,(Nat.div_lt_iff_lt_mul hp).mpr (by rw [h.len] at ht; exact ht),t % span k,
    Nat.mod_lt _ hp,?_⟩
  rw [start,Nat.mul_comm,Nat.div_add_mod]

theorem head (h : Pattern M k m) (hj : j < m) : col M (start k j) = (j,j,0) := by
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
    entry M 0 (p+q) = (q-1)%3+1+j := by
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

theorem roots :
    children M p = (List.range k).map (offset p) ++
      (if p+span k < M.length then [p+span k] else []) := by
  apply children_eq_of
  · rw [List.pairwise_append,List.pairwise_map]
    refine ⟨List.pairwise_lt_range.imp fun h => by unfold offset; omega,by split <;> simp,?_⟩
    intro a ha t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have := List.mem_range.mp hi
    split at ht
    · simp at ht; unfold offset; unfold span at *; omega
    contradiction
  intro c
  rw [List.mem_append,List.mem_map]
  constructor
  · rintro ⟨hl,hc⟩
    obtain ⟨hp,hu⟩ := b.zone le_rfl (by unfold span; omega) hl hc
    rcases hu.eq_or_lt with rfl|hu
    · exact .inr (by simp [hl])
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hp.le
    rw [b.parent (by omega) (by omega) hl] at hc
    refine .inl ⟨(q-1)/3,List.mem_range.mpr ?_,?_⟩
    · unfold span at hu; omega
    unfold offset
    split at hc <;> simp at hc <;> omega
  · rintro (⟨i,hi,rfl⟩ | hh)
    · have := List.mem_range.mp hi
      have he : 3*i+1 < span k := by unfold span; omega
      refine ⟨b.inside he,?_⟩
      rw [offset,b.parent (by omega) he.le (b.inside he),if_pos (by omega)]
    split at hh
    · rename_i h
      obtain rfl := List.mem_singleton.mp hh
      exact ⟨h,by rw [b.parent (by unfold span; omega) le_rfl h,if_pos (by unfold span; omega)]⟩
    contradiction

theorem kids (hi : i < k) :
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

theorem acol (hi : i < k) : col M (offset p i) = (1+j,j+1,1) := by
  rw [offset,b.part _ (by omega) (by unfold span; omega),
    show (3*i+1-1)%3=0 by omega]; rfl

theorem bcol' (hi : i < k) : col M (offset p i+1) = (2+j,j+1,1) := by
  rw [offset,Nat.add_assoc p,b.part _ (by omega) (by unfold span; omega),
    show (3*i+1+1-1)%3=1 by omega]; rfl

theorem dcol (hi : i < k) : col M (offset p i+2) = (3+j,j+1,0) := by
  rw [offset,Nat.add_assoc p,b.part _ (by omega) (by unfold span; omega),
    show (3*i+1+2-1)%3=2 by omega]; rfl

theorem bumpA (hi : i < k) : col M (offset p i+1) = bump M (offset p i) := by
  rw [b.bcol' hi,bump,e0_of_col (b.acol hi),e1_of_col (b.acol hi)]
  congr 1; omega

theorem limit (hi : i < k) : offset p i < M.length :=
  b.inside (by unfold span; omega : 3*i+1 < span k)

theorem parentA (hi : i < k) : par M 1 (offset p i) = some p :=
  b.parOne (by omega : 0 < 3*i+1) (by unfold span; omega) (b.limit hi)


theorem upgradeD (hi : i+1 < k) : upg M (offset p i+2) = some (offset p (i+1)) := by
  have hl := b.limit (show i+1 < k by omega)
  have he : offset p i+2+1 = offset p (i+1) := by unfold offset; omega
  have hp : par M 1 (offset p i+2) = some p := by
    rw [offset,Nat.add_assoc p]
    apply b.parOne (by omega) (by unfold span; omega)
    unfold offset at *; omega
  rw [upg,he,e1_of_col (b.dcol (show i < k by omega)),e2_of_col (b.dcol (show i < k by omega)),if_neg (by omega),hp]
  simp only [e0_of_col b.root,e2_of_col b.root]
  rw [if_pos ⟨b.parentA (show i+1 < k from hi),by rw [b.acol (show i+1 < k from hi)]; simp [Nat.add_comm]⟩]

theorem lastD (hi : i+1 = k) : upg M (offset p i+2) = none := by
  have hq : offset p i+2+1 = p+span k := by unfold span offset; omega
  cases he : upg M (offset p i+2) with
  | none => rfl
  | some c =>
    have he' := upg_succ_lt he
    obtain ⟨m,hm,_,hh,_⟩ := upg_spec he
    have hp : par M 1 (offset p i+2) = some p := by
      rw [offset,Nat.add_assoc p]
      apply b.parOne (by omega) (by unfold span; omega)
      unfold offset at *; omega
    rw [hp] at hm
    cases hm
    rw [hq] at he'
    have hc : c ≠ offset p i+2+1 := by
      intro ht; rw [ht,hq,b.edge he'] at hh; simp at hh
    have hx := upg_climb_e0 he hc
    rw [e0_of_col hh,hq,e0_of_col (b.edge he'),e0_of_col b.root] at hx
    omega

theorem bump_kids (hi : i < k) : children M (offset p i) = [offset p i+1] := by
  have := b.len
  rw [b.kids hi,if_pos (by unfold span at *; unfold offset; omega)]

theorem upgraded (hi : i+1 < k) : isUpg M (offset p (i+1)) = true := by
  rw [isUpg,List.any_eq_true]
  have := b.limit hi
  refine ⟨offset p i+2,List.mem_range.mpr ?_,by simp [b.upgradeD hi]⟩
  unfold offset at *; omega

theorem edge_parent (hl : p+span k < M.length) : par M 1 (p+span k) = some p :=
  b.parOne (by unfold span; omega) le_rfl hl

theorem edge_none (hl : p+span k < M.length) :
    upg M (p+span k) = none := by
  cases he : upg M (p+span k) with
  | none => rfl
  | some c =>
    obtain ⟨m,hm,_,hh,he'⟩ := upg_spec he
    rw [b.edge_parent hl] at hm; cases hm
    have ht := e0_of_col hh
    rw [e0_of_col b.root] at ht
    rcases he' with rfl|⟨hg,hg'⟩
    · have := b.beyond (p+span k+1) (by omega) (upg_succ_lt he); omega
    have hv := anc0_e0_lt hg hg'.ne
    rw [e0_of_col (b.edge hl)] at hv
    omega

end Block

namespace Pattern
variable (h : Pattern M k m)
include h

theorem edge (hj : j+1 < m) : upg M (start k (j+1)) = none := by
  rw [start_succ]; apply (h.block (by omega : j < m)).edge_none
  rw [← start_succ]; exact (h.block hj).root_lt

theorem clearRoot (hj : j < m) : isUpg M (start k j) ≠ true := by
  rw [ne_eq,isUpg,List.any_eq_true]
  rintro ⟨t,_,hu⟩
  obtain ⟨a,_,_,he,_⟩ := upg_spec (show upg M t = some (start k j) by simpa using hu)
  rw [h.head hj] at he
  simp at he

theorem clearFirst (hj : j < m) (hk : 0 < k) :
    isUpg M (offset (start k j) 0) ≠ true := by
  rw [ne_eq,isUpg,List.any_eq_true]
  rintro ⟨t,ht,hu⟩
  have he : upg M t = some (offset (start k j) 0) := by simpa using hu
  obtain ⟨l,hl,q,hq,rfl⟩ := h.locate (List.mem_range.mp ht)
  have b := h.block hl
  rcases Nat.eq_zero_or_pos q with rfl|hp
  · rw [Nat.add_zero] at he
    cases l with
    | zero => exact (upg_e12 he).1 (e1_of_col (h.head hl))
    | succ l => rw [h.edge hl] at he; contradiction
  have hr : (q-1)%3 = 2 := by
    by_contra hn
    have hv : entry M 2 (start k l + q) = 1 := by
      rw [e2_of_col (b.part _ hp hq)]; simp [hn]
    exact (upg_e12 he).2 hv
  have hs : (q-1)/3 < k := by unfold span at hq; omega
  rw [show start k l + q = offset (start k l) ((q-1)/3)+2 by unfold offset; omega] at he
  rcases Nat.eq_or_lt_of_le (show (q-1)/3+1 ≤ k from hs) with hs|hs
  · rw [b.lastD hs] at he; contradiction
  rw [b.upgradeD hs] at he
  have hh := (h.block hj).acol hk
  have hh' := Option.some.inj he
  rw [← hh',b.acol hs] at hh
  simp at hh
  subst j; unfold offset at hh'; omega

end Pattern

#print axioms pattern
#print axioms Pattern.clearFirst
end Ytosk.Inverse.Strip
