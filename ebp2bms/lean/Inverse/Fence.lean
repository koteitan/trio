import Inverse.Spine

/-! # A block starting at (211) does not read the following block -/
namespace Ytosk.Inverse.Groups
open T Relation Forest Markers Graft
open Stack (Tree)
variable {d r : Nat} {M N P : Mat} {i j a k : Nat} {ρ : Valn} {x : T}

def section3 (P M : Mat) := graft P (shift M)

theorem length (P M : Mat) : (section3 P M).length = P.length + M.length := by
  simp [section3,shift,len]

theorem row (P : Mat) (hi : i < M.length) :
    entry (section3 P M) 0 (P.length+i) = entry M 0 i + 3 := by
  have h1 := glength (P := []) |>.mpr hi
  have h2 := glength (P := []) |>.mpr h1
  have h3 := p0 (P := P) h2
  rw [p0 h1,p0 hi] at h3
  simpa [section3,shift,ix] using h3

def liftBy : Nat → Mat → Mat
  | 0, M => M
  | n+1, M => graft [] (liftBy n M)

def slice (d : Nat) (P M : Mat) := graft P (liftBy d M)

theorem lift_length (d : Nat) (M : Mat) : (liftBy d M).length = M.length := by
  induction d <;> simp_all [liftBy,len]

theorem slice_length (d : Nat) (P M : Mat) : (slice d P M).length = P.length + M.length := by
  rw [slice,len,lift_length]

theorem lift_shift (d : Nat) (M : Mat) : liftBy d M = TRIO.shiftr01 d 0 M := by
  induction d with
  | zero => rw [TRIO.shiftr01_zero,liftBy]
  | succ d ih => simp [liftBy,ih,graft,TRIO.shiftr01,Lift.up,Function.comp_def,Nat.add_assoc]

theorem slice_shift (d : Nat) (P M : Mat) : slice d P M = P ++ TRIO.shiftr01 (d+1) 0 M := by
  simp [slice,graft,lift_shift,TRIO.shiftr01,Lift.up,Function.comp_def,Nat.add_assoc]

theorem slice_row (d : Nat) (P : Mat) (hi : i < M.length) :
    entry (slice d P M) 0 (P.length+i) = entry M 0 i + (d+1) := by
  rw [slice_shift,entry0_getD]
  simp [entry,TRIO.shiftr01,List.getD_eq_getElem?_getD,hi]

theorem weak (d : Nat) (h : SInvX M) : Shift.Weak (liftBy d M) := by
  induction d with
  | zero => exact Shift.base h
  | succ d ih => exact Shift.shift ih

theorem revert_lift (h : SInvX M) (hc : Cons (liftBy d M) ρ) : Cons M ρ := by
  induction d with
  | zero => exact hc
  | succ d ih =>
    have he := Shift.inner (P := []) (weak d h) hc
    have hh : Graft.inside [] ρ = ρ := by simp [Graft.inside,ix]
    rw [hh] at he
    exact ih he

/-- No later upgrade reaches across k. -/
def Protected (N : Mat) (k : Nat) :=
  ∀ j i, k ≤ j → j < N.length → upg N j = some i → k ≤ i

structure Block (N P M : Mat) (d r : Nat) : Prop where
  size : P.length + M.length ≤ N.length
  pre : N.take (P.length + M.length) = slice d P M
  start : 0 < P.length
  edge : col P (P.length-1) = (d,r,1)
  inv : SInvX M
  next : P.length + M.length < N.length → entry N 0 (P.length + M.length) = d

namespace Block
variable (h : Block N P M d r)
include h

theorem at_edge : col N (P.length-1) = (d,r,1) := by
  have := h.start
  rw [← col_take _ (by omega : P.length-1 < P.length+M.length),h.pre,
    ← col_take _ (by omega : P.length-1 < P.length),slice,graft,List.take_left,h.edge]

theorem at_row (hi : i < M.length) :
    entry N 0 (P.length+i) = entry M 0 i + (d+1) := by
  rw [← entry_take _ _ (by omega : P.length+i < P.length+M.length),h.pre,slice_row d _ hi]

theorem after (hi : P.length-1 ≤ i) (hl : i < P.length+M.length) : d ≤ entry N 0 i := by
  rcases hi.eq_or_lt with rfl|ht
  · exact (e0_of_col h.at_edge).symm.le
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show P.length ≤ i by omega)
  rw [h.at_row (by omega)]; omega

theorem source (hi : P.length ≤ i) (hl : i < P.length+M.length)
    (hu : upg N i = some j) : P.length ≤ j ∧ d+1 < entry N 0 j := by
  obtain ⟨m,hm,hj,hc,_⟩ := upg_spec hu
  have he := (upg_e12 hu).1
  rw [← par_take _ _ _ hl,h.pre,slice] at hm
  rw [← entry_take _ _ hl,h.pre,slice] at he
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
  have hn : i < (liftBy d M).length := by rw [lift_length]; omega
  have ht : entry (liftBy d M) 1 i ≠ 0 := by rwa [← p1 (P := P) hn]
  have hw : Shift.Weak (liftBy d M) := weak d h.inv
  obtain ⟨l,hh⟩ := hw.exists1 i hn ht
  have hv : par (graft P (liftBy d M)) 1 (P.length+i) = some (P.length+l) := (Graft.par1 hn).mpr hh
  rw [hv] at hm
  cases hm
  have := par_lt _ _ _ _ hj
  have hl' := par_lt _ _ _ _ hh
  rw [lift_length] at hn
  rw [e0_of_col hc,h.at_row (by omega)]; omega

theorem protect (hs : Protected N (P.length+M.length)) : Protected N (P.length-1) := by
  intro j i hj hl hu
  rcases Nat.lt_or_ge j (P.length+M.length) with hg|hg
  · rcases hj.eq_or_lt with rfl|ht
    · have hh := (upg_e12 hu).2
      rw [e2_of_col h.at_edge] at hh
      contradiction
    exact (Nat.sub_le _ _).trans (h.source (by omega) hg hu).1
  exact le_trans (by omega) (hs j i hg hl hu)

theorem prev : upg N (P.length + M.length-1) = none := by
  have := h.start
  have ht := h.size
  cases he : upg N (P.length+M.length-1) with
  | none => rfl
  | some j =>
    have hs := upg_succ_lt he
    rw [Nat.sub_add_cancel (by omega)] at hs
    by_cases hm : M.length = 0
    · rw [hm,Nat.add_zero] at he
      have hh := (upg_e12 he).2
      rw [e2_of_col h.at_edge] at hh
      contradiction
    have hh := (h.source (by omega) (by omega) he).2
    have hj := h.next hs
    by_cases hv : j = P.length+M.length-1+1
    · rw [hv,Nat.sub_add_cancel (by omega),hj] at hh; omega
    have hl := upg_climb_e0 he hv
    rw [Nat.sub_add_cancel (by omega),hj] at hl; omega

theorem old_upg (hi : i < (P.length+M.length)) : upg (N.take (P.length+M.length)) i = upg N i := by
  rcases Nat.lt_or_ge (i+1) (P.length+M.length) with he|he
  · exact upg_take N he
  rw [show i = (P.length+M.length)-1 by omega,upg_take_last N h.size (by have := h.start; omega),h.prev]

theorem old_is (hn : P.length-1 ≤ i) (hi : i < (P.length+M.length)) : isUpg (N.take (P.length+M.length)) i = isUpg N i := by
  apply Bool.eq_iff_iff.mpr
  rw [isUpg_take N h.size i]
  unfold isUpg
  rw [List.any_eq_true]
  have := h.size
  constructor
  · rintro ⟨j,hj,hu⟩
    exact ⟨j,List.mem_range.mpr (by omega),by simp [hu]⟩
  · rintro ⟨j,hj,hu⟩
    have h' : upg N j = some i := by simpa using hu
    refine ⟨j,?_,h'⟩
    have hj' : j < (P.length+M.length) := by
      by_contra he
      have hh := h.next (lt_of_le_of_lt (le_of_not_gt he) (List.mem_range.mp hj))
      obtain ⟨_,_,_,_,hu⟩ := upg_spec h'
      rcases hu with he'|⟨ha,_⟩
      · omega
      have := anc0_e0_lt (anc_between ha _ hi.le (le_of_not_gt he)) hi.ne
      have := h.after hn hi
      omega
    by_contra he
    rw [show j = (P.length+M.length)-1 by omega,h.prev] at h'
    contradiction

theorem old_child (hi : i < (P.length+M.length)) (hn : P.length-1 ≤ i) (hj : j ∈ Ytosk.children N i) : j < (P.length+M.length) := by
  by_contra he
  obtain ⟨hl,hp⟩ := mem_children_iff.mp hj
  have ht := h.after hn hi
  have hh := h.next (by omega)
  obtain ⟨_,hx,hs⟩ := (par0_spec _).mp hp
  rcases (le_of_not_gt he).eq_or_lt with rfl|hg
  · omega
  have := hs _ hi hg
  omega

theorem old_kids (hi : i < (P.length+M.length)) (hn : P.length-1 ≤ i) :
    Ytosk.children (N.take (P.length+M.length)) i = Ytosk.children N i := by
  rw [children_take,List.filter_eq_self]
  exact fun _ hj => decide_eq_true (h.old_child hi hn hj)

theorem old_topped (hi : i < (P.length+M.length)) (hn : P.length-1 ≤ i) : topped (N.take (P.length+M.length)) i = topped N i := by
  unfold topped
  rw [h.old_kids hi hn]
  cases he : (Ytosk.children N i).getLast? with
  | none => rfl
  | some j =>
    simp only
    rw [col_take N (h.old_child hi hn (List.mem_of_getLast? he)),bump_take N hi]

theorem old_cnt {ρ : Valn} (hi : i < (P.length+M.length)) (hn : P.length-1 ≤ i) (hc : j ∈ Ytosk.children (N.take (P.length+M.length)) i) :
    cnt (N.take (P.length+M.length)) ρ i j = cnt N ρ i j := by
  obtain ⟨hj,hk⟩ := mem_children hc
  rw [List.length_take] at hk
  have hl : j < (P.length+M.length) := by omega
  unfold cnt
  rw [col_take N hl,bump_take N hi,h.old_is (by omega) hl,h.old_topped hl (by omega)]

theorem same_o {ρ : Valn} (hi : i < (P.length+M.length)) (hn : P.length-1 ≤ i) :
    oRhs (N.take (P.length+M.length)) ρ i = oRhs N ρ i := by
  unfold oRhs
  rw [List.map_congr_left (fun _ hc => h.old_cnt (ρ := ρ) hi hn hc),
    h.old_kids hi hn]

theorem same_v {ρ : Valn} (hi : i < (P.length+M.length)) (hn : P.length-1 ≤ i) :
    vRhs (N.take (P.length+M.length)) ρ i = vRhs N ρ i := by
  unfold vRhs
  rw [entry_take N 1 hi, entry_take N 2 hi, par_take N 1 i hi, h.old_upg hi]
  have he : ∀ j ∈ Ytosk.children (N.take (P.length+M.length)) i, bumpTerm (N.take (P.length+M.length)) ρ i j = bumpTerm N ρ i j := by
    intro j hj
    obtain ⟨hjl,hjx⟩ := mem_children hj
    rw [List.length_take] at hjx
    unfold bumpTerm
    rw [col_take N (by omega), bump_take N hi, h.old_kids (by omega : j < (P.length+M.length)) (by omega : P.length-1 ≤ j)]
  rw [List.map_congr_left he, h.old_kids hi hn]


end Block

theorem restrict {ρ : Valn} (h : Shift.Weak M)
    (hc : ∀ i, P.length ≤ i → i < (graft P M).length →
      ρ.o i = oRhs (graft P M) ρ i ∧ ρ.v i = vRhs (graft P M) ρ i) :
    Cons M (Graft.inside P ρ) := by
  intro i hi
  obtain ⟨ho,hv⟩ := hc (ix P i) (Nat.le_add_right _ _) (glength.mpr hi)
  constructor
  · rw [oRhs, Graft.kids, List.map_map] at ho
    have he : (children M i).map (cnt (graft P M) ρ (ix P i) ∘ ix P) =
        (children M i).map (cnt M (Graft.inside P ρ) i) := by
      apply List.map_congr_left
      intro j hj
      have hl := (mem_children hj).2
      simp only [Function.comp_apply, cnt, Graft.bump_iff hi hl, Shift.is_upgrade h hl, Graft.top_eq hl, Graft.inside]
    rw [he] at ho; exact ho
  · rw [vRhs, p1 hi, p2 hi] at hv
    rw [vRhs]
    by_cases hz : entry M 1 i = 0
    · rw [if_pos hz] at hv ⊢; exact hv
    obtain ⟨m,hm⟩ := h.exists1 i hi hz
    rw [if_neg hz, (Graft.par1 hi).mpr hm, vOpt, Shift.upgrade h hi, Graft.kids, List.map_map] at hv
    rw [if_neg hz,hm,vOpt]
    have he : (children M i).map (bumpTerm (graft P M) ρ (ix P i) ∘ ix P) =
        (children M i).map (bumpTerm M (Graft.inside P ρ) i) := by
      apply List.map_congr_left
      intro j hj
      simp only [Function.comp_apply, bumpTerm, Graft.bump_iff hi (mem_children hj).2, Graft.kids, List.map_map]
      rfl
    rw [he] at hv
    cases hu : upg M i <;> rw [hu] at hv <;> exact hv



namespace Block
variable (h : Block N P M d r)
include h

theorem children_eq :
    children N (P.length-1) = (roots M).map (P.length + ·) := by
  have hw := h.start
  have hs := h.inv
  have ht := h.size
  apply eq_of_sorted_mem _ _ (children_sorted _ _)
  · exact List.Pairwise.map _ (fun a b h => by omega) (roots_sorted _)
  intro j
  rw [List.mem_map]
  constructor
  · intro hj
    have hl := h.old_child (by omega : P.length-1 < P.length+M.length) le_rfl hj
    obtain ⟨_,hp⟩ := mem_children_iff.mp hj
    obtain ⟨hh,_,hb⟩ := (par0_spec _).mp hp
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show P.length ≤ j by omega)
    have hj' : j < M.length := by omega
    have he : entry M 0 j = 0 := by
      by_cases hz : j = 0
      · rw [hz,hs.e00]
      have hv := hb (P.length+0) (by omega) (by omega)
      rw [h.at_row hj',h.at_row (by omega),hs.e00] at hv; omega
    exact ⟨j,mem_roots.mpr ⟨hj',by rw [col_eq_entries,he,hs.r01 j he,hs.r12 j (hs.r01 j he)]⟩,rfl⟩
  rintro ⟨j,hj,rfl⟩
  obtain ⟨hl,he⟩ := mem_roots.mp hj
  refine mem_children_iff.mpr ⟨by omega,(par0_spec _).mpr ⟨by omega,?_,?_⟩⟩
  · rw [h.at_row hl,e0_of_col he,e0_of_col h.at_edge]; omega
  intro i hi hi'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show P.length ≤ i by omega)
  rw [h.at_row hl,e0_of_col he,h.at_row (by omega)]; omega

theorem value (ht : Tree M x) (hc : Cons N ρ) :
    sumN ((children N (P.length-1)).map ρ.o) = x := by
  have hv : Cons (liftBy d M) (Graft.inside P ρ) := by
    apply restrict (weak d h.inv)
    change ∀ i, P.length ≤ i → i < (slice d P M).length →
      ρ.o i = oRhs (slice d P M) ρ i ∧ ρ.v i = vRhs (slice d P M) ρ i
    rw [slice_length,← h.pre]
    intro i hi hl
    rw [h.same_o hl (by omega),h.same_v hl (by omega)]
    exact hc i (hl.trans_le h.size)
  have he := Continuity.root_sum ht (revert_lift h.inv hv)
  rw [h.children_eq,List.map_map]
  simpa [Graft.inside,ix,Function.comp_def] using he

end Block

#print axioms Block.protect
#print axioms Block.value
end Ytosk.Inverse.Groups
