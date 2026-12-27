import Inverse.VaultRestrict
import Inverse.IndexPair

/-! # A band of 211 columns may also end just before the next 111 -/
namespace Ytosk.Inverse.Vault.OpenBand
open T Relation Forest Markers Groups
open Stack (Tree)
open Woods (Ground)
variable {N M P : Mat} {d r i j a b k : Nat} {ρ : Valn} {L : List (Mat × T)}

theorem noLink (h : Ground N P M d) (hi : P.length ≤ i)
    (hl : i < P.length+M.length) : ¬TRIO.le1 N 0 i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rintro ⟨h₀,h₁,h₂⟩
    have := h.start
    rcases ReflTransGen.cases_tail h₂ with e|⟨m,hm,hp⟩
    · omega
    have hv := (par1_iff _ h₁).mpr hp
    have he : entry N 1 i ≠ 0 := by
      have hlt := hp.2.2.2.1
      rw [← entry_eq,← entry_eq] at hlt
      omega
    have hl' := par_lt _ _ _ _ hv
    apply ih m hl' _ (by omega) ⟨h₀,by omega,hm⟩
    rw [← par_take _ _ _ hl,h.pre,slice] at hv
    rw [← entry_take _ _ hl,h.pre,slice] at he
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
    have hn : i < (liftBy d M).length := by rw [lift_length]; omega
    have ht : entry (liftBy d M) 1 i ≠ 0 := by rwa [← Graft.p1 (P := P) hn]
    obtain ⟨l,hh⟩ := (weak d h.inv).exists1 i hn ht
    have hq : par (Graft.graft P (liftBy d M)) 1 (P.length+i) = some (P.length+l) :=
      (Graft.par1 hn).mpr hh
    rw [hq] at hv
    cases hv; omega

theorem children_eq (h : Ground N P M d) (he' : entry N 0 (P.length-1) = d) :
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
    obtain ⟨hN,hp⟩ := mem_children_iff.mp hj
    obtain ⟨hh,hu,hb⟩ := (par0_spec _).mp hp
    have hl : j < P.length+M.length := by
      by_contra! hg
      have ht := h.next (hg.trans_lt hN)
      rcases hg.eq_or_lt with he|he
      · rw [he] at ht; omega
      have := hb _ (by omega) he
      omega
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
  · rw [h.at_row hl,e0_of_col he,he']; omega
  intro i hi hi'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show P.length ≤ i by omega)
  rw [h.at_row hl,e0_of_col he,h.at_row (by omega)]; omega

theorem band_view (he : N.take (P.length+(pieces L).length) = P ++ Groups.band d r L)
    (hs : P.length+(pieces L).length ≤ N.length)
    (hn : P.length+(pieces L).length < N.length → entry N 0 (P.length+(pieces L).length) ≤ d)
    (ht : Sound L) (hc : Cons N ρ) : BandView N P.length d r L ρ := by
  induction L generalizing P with
  | nil =>
    rw [show pieces [] = [] from rfl,List.length_nil,Nat.add_zero] at hs
    constructor <;> simp [starts,pieces] <;> intros <;> omega
  | cons p L ih =>
    rcases p with ⟨M,x⟩
    let Q := P ++ [(d,r,1)]
    let R := slice d Q M
    have hq : Q.length = P.length+1 := by simp [Q]
    have hq' : Q.length-1 = P.length := by omega
    have hr : R.length = Q.length+M.length := slice_length ..
    have hm : Tree M x := ht (M,x) (by simp)
    have hl : P.length+(pieces ((M,x)::L)).length = R.length+(pieces L).length := by
      rw [piece_len]; omega
    rw [hl] at he hs hn
    rw [band_step] at he
    have he' : N.take (R.length+(pieces L).length) = R ++ Groups.band d r L := he
    have hv := ih he' hs hn (fun p hp => ht p (by simp [hp]))
    have hb : Ground N Q M d := by
      refine ⟨by omega,?_,by omega,Tower.inv hm,?_⟩
      · rw [← hr,← Nat.min_eq_left (Nat.le_add_right R.length (pieces L).length),← List.take_take,
          he',List.take_left]
      rw [← hr]
      intro hg
      cases L with
      | nil => exact hn hg
      | cons p L =>
        have hi : R.length < R.length+(pieces (p::L)).length := by
          rcases p with ⟨M,x⟩; rw [piece_len]; omega
        rw [← entry_take _ _ hi,he']
        exact le_of_eq (e0_of_col (show col (R ++ Groups.band d r (p::L)) R.length = (d,r,1) from
          Blocks.col_right R (Groups.band d r (p::L)) 0))
    have hrow : ∀ i, P.length < i → i < R.length → d < entry N 0 i := by
      intro i hi hi'
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show Q.length ≤ i by omega)
      rw [hb.at_row (by omega)]; omega
    have hedge : col N P.length = (d,r,1) := by
      rw [← col_take _ (by omega : P.length < Q.length+M.length),hb.pre,
        ← col_take _ (by omega : P.length < Q.length),slice,Graft.graft,List.take_left]
      exact Blocks.col_right P [(d,r,1)] 0
    have hv' := hv
    rw [hr,hq] at hv'
    constructor
    · intro j i hj hj' hu
      rw [hl] at hj'
      rcases Nat.lt_or_ge j R.length with h|h
      · rcases hj.eq_or_lt with rfl|hg
        · exact ((upg_e12 hu).2 (e2_of_col hedge)).elim
        have := (hb.source (by omega) (by omega) hu).1; omega
      have := hv.safe j i h hj' hu; omega
    · intro i hi hi'
      rw [hl] at hi'
      rcases Nat.lt_or_ge i R.length with h|h
      · rcases hi.eq_or_lt with rfl|ht
        · exact (e0_of_col hedge).symm.le
        exact (hrow _ ht h).le
      exact hv.past _ h hi'
    · intro i
      rw [starts,List.mem_cons,hv'.hits,hl]
      have hx : entry N 0 P.length = d := e0_of_col hedge
      by_cases h : i = P.length
      · subst i; omega
      by_cases ha : P.length < i ∧ i < R.length
      · have := hrow _ ha.1 ha.2; omega
      omega
    · intro i hi
      rw [starts,List.mem_cons] at hi
      rcases hi with rfl|h
      · exact hedge
      exact hv'.cols i h
    · intro i hi hi' hg
      rw [hl] at hi'
      rcases Nat.lt_or_ge i R.length with h|h
      · have := e0_of_col hedge
        have he : i ≠ P.length := by rintro rfl; omega
        exact noLink hb (by omega) (by omega)
      exact hv.unlinked _ h hi' hg
    · have hh : sumN ((children N (Q.length-1)).map ρ.o) = x := by
        rw [children_eq hb (by rw [hq'];exact e0_of_col hedge),hb.values hm hc,Mountain.total hm.data.2.2.ot]
      rw [hq'] at hh
      rw [starts,List.map_cons,hv'.sums,List.map_cons]
      exact congrArg (· :: L.map Prod.snd) hh


#print axioms band_view
end Ytosk.Inverse.Vault.OpenBand
