import Inverse.Focus

/-! # Restriction to a shifted countable forest before a lower column -/
namespace Ytosk.Inverse.Woods
open T Relation Forest Graft Groups
open Stack (Tree)
variable {P M N : Mat} {d i j p : Nat} {x : T} {ρ : Valn}

structure Ground (N P M : Mat) (d : Nat) : Prop where
  size : P.length + M.length ≤ N.length
  pre : N.take (P.length + M.length) = slice d P M
  start : 0 < P.length
  inv : SInvX M
  next : P.length + M.length < N.length → entry N 0 (P.length + M.length) ≤ d

namespace Ground
variable (h : Ground N P M d)
include h

theorem at_row (hi : i < M.length) :
    entry N 0 (P.length+i) = entry M 0 i + (d+1) := by
  rw [← entry_take _ _ (by omega : P.length+i < P.length+M.length),h.pre,slice_row d _ hi]

theorem at_row_pos (hn : P.length ≤ i) (hi : i < P.length+M.length) : d < entry N 0 i := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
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
  have hw : Markers.Shift.Weak (liftBy d M) := weak d h.inv
  obtain ⟨l,hh⟩ := hw.exists1 i hn ht
  have hv : par (graft P (liftBy d M)) 1 (P.length+i) = some (P.length+l) := (Graft.par1 hn).mpr hh
  rw [hv] at hm
  cases hm
  have := par_lt _ _ _ _ hj
  have hl' := par_lt _ _ _ _ hh
  rw [lift_length] at hn
  rw [e0_of_col hc,h.at_row (by omega)]; omega

theorem prev (hm : 0 < M.length) : upg N (P.length + M.length-1) = none := by
  have := h.start
  have ht := h.size
  cases he : upg N (P.length+M.length-1) with
  | none => rfl
  | some j =>
    have hs := upg_succ_lt he
    rw [Nat.sub_add_cancel (by omega)] at hs
    have hh := (h.source (by omega) (by omega) he).2
    have hj := h.next hs
    by_cases hv : j = P.length+M.length-1+1
    · rw [hv,Nat.sub_add_cancel (by omega)] at hh; omega
    have hl := upg_climb_e0 he hv
    rw [Nat.sub_add_cancel (by omega)] at hl; omega

theorem old_upg (hn : P.length ≤ i) (hi : i < (P.length+M.length)) : upg (N.take (P.length+M.length)) i = upg N i := by
  rcases Nat.lt_or_ge (i+1) (P.length+M.length) with he|he
  · exact upg_take N he
  rw [show i = (P.length+M.length)-1 by omega,upg_take_last N h.size (by have := h.start; omega),h.prev (by omega)]

theorem old_is (hn : P.length ≤ i) (hi : i < (P.length+M.length)) : isUpg (N.take (P.length+M.length)) i = isUpg N i := by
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
      have := h.at_row_pos hn hi
      omega
    by_contra he
    rw [show j = (P.length+M.length)-1 by omega,h.prev (by omega)] at h'
    contradiction

theorem old_child (hi : i < (P.length+M.length)) (hn : P.length ≤ i) (hj : j ∈ Ytosk.children N i) : j < (P.length+M.length) := by
  by_contra he
  obtain ⟨hl,hp⟩ := mem_children_iff.mp hj
  have ht := h.at_row_pos hn hi
  have hh := h.next (by omega)
  obtain ⟨_,hx,hs⟩ := (par0_spec _).mp hp
  rcases (le_of_not_gt he).eq_or_lt with rfl|hg
  · omega
  have := hs _ hi hg
  omega

theorem old_kids (hi : i < (P.length+M.length)) (hn : P.length ≤ i) :
    Ytosk.children (N.take (P.length+M.length)) i = Ytosk.children N i := by
  rw [children_take,List.filter_eq_self]
  exact fun _ hj => decide_eq_true (h.old_child hi hn hj)

theorem old_topped (hi : i < (P.length+M.length)) (hn : P.length ≤ i) : topped (N.take (P.length+M.length)) i = topped N i := by
  unfold topped
  rw [h.old_kids hi hn]
  cases he : (Ytosk.children N i).getLast? with
  | none => rfl
  | some j =>
    simp only
    rw [col_take N (h.old_child hi hn (List.mem_of_getLast? he)),bump_take N hi]

theorem old_cnt {ρ : Valn} (hi : i < (P.length+M.length)) (hn : P.length ≤ i) (hc : j ∈ Ytosk.children (N.take (P.length+M.length)) i) :
    cnt (N.take (P.length+M.length)) ρ i j = cnt N ρ i j := by
  obtain ⟨hj,hk⟩ := mem_children hc
  rw [List.length_take] at hk
  have hl : j < (P.length+M.length) := by omega
  unfold cnt
  rw [col_take N hl,bump_take N hi,h.old_is (by omega) hl,h.old_topped hl (by omega)]

theorem same_o {ρ : Valn} (hi : i < (P.length+M.length)) (hn : P.length ≤ i) :
    oRhs (N.take (P.length+M.length)) ρ i = oRhs N ρ i := by
  unfold oRhs
  rw [List.map_congr_left (fun _ hc => h.old_cnt (ρ := ρ) hi hn hc),
    h.old_kids hi hn]

theorem same_v {ρ : Valn} (hi : i < (P.length+M.length)) (hn : P.length ≤ i) :
    vRhs (N.take (P.length+M.length)) ρ i = vRhs N ρ i := by
  unfold vRhs
  rw [entry_take N 1 hi, entry_take N 2 hi, par_take N 1 i hi, h.old_upg hn hi]
  have he : ∀ j ∈ Ytosk.children (N.take (P.length+M.length)) i, bumpTerm (N.take (P.length+M.length)) ρ i j = bumpTerm N ρ i j := by
    intro j hj
    obtain ⟨hjl,hjx⟩ := mem_children hj
    rw [List.length_take] at hjx
    unfold bumpTerm
    rw [col_take N (by omega), bump_take N hi, h.old_kids (by omega : j < (P.length+M.length)) (by omega : P.length ≤ j)]
  rw [List.map_congr_left he, h.old_kids hi hn]



theorem values (ht : Tree M x) (hc : Cons N ρ) :
    ((roots M).map (P.length + ·)).map ρ.o = summands x := by
  have hv : Cons (liftBy d M) (Graft.inside P ρ) := by
    apply restrict (weak d h.inv)
    change ∀ i, P.length ≤ i → i < (slice d P M).length →
      ρ.o i = oRhs (slice d P M) ρ i ∧ ρ.v i = vRhs (slice d P M) ρ i
    rw [slice_length,← h.pre]
    intro i hi hl
    rw [h.same_o hl hi,h.same_v hl hi]
    exact hc i (hl.trans_le h.size)
  obtain ⟨rk,hrk⟩ := rk_std ht.data.1 ht.data.2.1
  have he := ht.data.2.2.eq [] _ rk (revert_lift h.inv hv) hrk
  simpa [Graft.inside,ix,Function.comp_def] using he

theorem kids (ha : Seat N p (d+1) P.length) :
    (children N p).filter (fun j => decide (P.length ≤ j ∧ j < P.length+M.length)) =
      (roots M).map (P.length + ·) := by
  apply eq_of_sorted_mem _ _ ((children_sorted N p).filter _)
  · exact List.Pairwise.map _ (fun a b h => by omega) (roots_sorted _)
  have hs := h.inv
  have ht := h.size
  have hh := ha.height
  have hp := ha.prev
  intro j
  rw [List.mem_filter,decide_eq_true_eq,List.mem_map]
  constructor
  · rintro ⟨hj,hl,hu⟩
    obtain ⟨_,hpar⟩ := mem_children_iff.mp hj
    obtain ⟨_,_,hb⟩ := (par0_spec _).mp hpar
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
    have hj' : j < M.length := by omega
    have he : entry M 0 j = 0 := by
      by_cases hz : j = 0
      · rw [hz,hs.e00]
      have hv := hb (P.length+0) (by omega) (by omega)
      rw [h.at_row hj',h.at_row (by omega),hs.e00] at hv; omega
    exact ⟨j,mem_roots.mpr ⟨hj',by rw [col_eq_entries,he,hs.r01 j he,hs.r12 j (hs.r01 j he)]⟩,rfl⟩
  rintro ⟨j,hj,rfl⟩
  obtain ⟨hl,he⟩ := mem_roots.mp hj
  refine ⟨mem_children_iff.mpr ⟨by omega,(par0_spec _).mpr ⟨by omega,?_,?_⟩⟩,by omega⟩
  · rw [h.at_row hl,e0_of_col he]; omega
  intro i hi hi'
  rw [h.at_row hl,e0_of_col he,Nat.zero_add]
  rcases lt_or_ge i P.length with h'|h'
  · exact ha.after i hi h'
  exact h.at_row_pos h' (by omega)

theorem clean (hj : j ∈ roots M) : entry N 2 (P.length+j) = 0 := by
  obtain ⟨hl,hj'⟩ := mem_roots.mp hj
  rw [← entry_take _ _ (by omega : P.length+j < P.length+M.length),h.pre,
    slice_shift,← show ix P j = P.length+j from rfl,ex2 (by simp [TRIO.shiftr01,hl])]
  simpa [entry,TRIO.shiftr01,List.getD_eq_getElem?_getD,hl] using (e2_of_col hj')

theorem terms (ha : Seat N p (d+1) P.length) (ht : Tree M x) (hc : Cons N ρ) :
    ((children N p).filter (fun j => decide (P.length ≤ j ∧ j < P.length+M.length))).map
      (cnt N ρ p) = summands x := by
  rw [h.kids ha,← h.values ht hc,List.map_map,List.map_map]
  apply List.map_congr_left
  intro j hj; exact Lift.clean (h.clean hj)

end Ground
#print axioms Ground.terms
end Ytosk.Inverse.Woods
