import Inverse.Layer

/-! # Structure of a row-two expansion with preceding (211) branches -/
namespace Ytosk.Inverse.Layers
open T Relation Groups Forest
open Third (offset span)
variable {M N : Mat} {k m j q i p t a : Nat} {L : List (Mat × T)} {ρ : Valn}

def cap (k : Nat) (L : List (Mat × T)) : Mat := Groups.chain k L ++ [(2,1,1)]

theorem stem_size (k : Nat) : (stem k).length = span k := by
  rw [stem_length]; unfold Markers.width span; omega

theorem chain_size (k : Nat) (L : List (Mat × T)) : (Groups.chain k L).length = size k L := by
  rw [Groups.chain,List.length_append,stem_size]; rfl

theorem cap_size (k : Nat) (L : List (Mat × T)) : (cap k L).length = size k L + 1 := by
  rw [cap,List.length_append,chain_size]; rfl

theorem cap_last (k : Nat) (L : List (Mat × T)) : col (cap k L) (size k L) = (2,1,1) := by
  rw [← chain_size]; exact Blocks.col_right _ [(2,1,1)] 0

theorem front (L : List (Mat × T)) (k : Nat) :
    (cap k L).take (span k) = Mlen (span k) := by
  have he : Markers.width k-1 = span k := by unfold Markers.width span; omega
  rw [cap,Groups.chain,List.append_assoc,← stem_size k,List.take_left]
  rw [stem_size,stem,he]

theorem front_col (L : List (Mat × T)) (hi : i < span k) :
    col (cap k L) i = bcol i := by rw [← col_take _ hi,front,Mlen_col hi]

theorem tail_col (k : Nat) (hi : i < (pieces L).length) :
    col (cap k L) (span k+i) = col (pieces L) i := by
  rw [← col_take _ (by rw [chain_size,size]; omega : span k+i < (Groups.chain k L).length),
    cap,List.take_left,Groups.chain,← stem_size k,Blocks.col_right]

theorem original_view (k : Nat) (ht : Sound L) (hc : Cons (cap k L) ρ) :
    BandView (cap k L) (span k) 2 1 L ρ := by
  apply of_cols (by rw [cap_size,size]; omega) (fun _ hi => tail_col k hi)
    (fun _ => e0_of_col (cap_last k L)) ht hc

theorem parent (ht : Sound L) (hc : Cons (cap k L) ρ) (hi : span k ≤ i)
    (hl : i ≤ size k L) (he : entry (cap k L) 0 i = 2) :
    par (cap k L) 1 i = some 0 := by
  have hv := original_view _ ht hc
  have hh : col (cap k L) i = (2,1,1) := by
    rcases hl.eq_or_lt with rfl|h
    · exact cap_last ..
    exact hv.cols _ ((hv.hits _).mpr ⟨hi,h,he⟩)
  have h2 : 2 ≤ span k := by unfold span; omega
  have ha : col (cap k L) (span k-1) = (1,1,1) := by
    rw [front_col _ (by omega)]
    simp [bcol,show span k-1 ≠ 0 by omega,show (span k-1-1)%3 = 0 by unfold span; omega]
  have h0 : col (cap k L) 0 = (0,0,0) := front_col _ (by omega)
  have hp : par (cap k L) 0 i = some (span k-1) := by
    rw [par0_spec,he,e0_of_col ha]
    exact ⟨by omega,by decide,fun t ht ht' => hv.past t (by omega) (by unfold size at hl; omega)⟩
  have hp' : par (cap k L) 0 (span k-1) = some 0 := by
    rw [par0_spec,e0_of_col ha,e0_of_col h0]
    refine ⟨by omega,by decide,fun t ht ht' => ?_⟩
    rw [← entry_take _ _ (by omega : t < span k),front]
    exact Mlen_e0_pos (by omega) ht
  rw [par,hp,climb,e1_of_col ha,e1_of_col hh,if_neg (by simp),hp']
  cases i with
  | zero => omega
  | succ => rw [climb,e1_of_col h0,if_pos (by simp)]

theorem expanded (ht : Sound L) (hc : Cons (cap k L) ρ) (m : Nat) :
    expand (cap k L) m = TRIO.gexp (cap k L) 0 (size k L) 2 1 m := by
  have hl : (cap k L).length-1 = size k L := by simp [cap_size]
  have hv := cap_last k L
  have hh : col (cap k L) 0 = (0,0,0) := front_col _ (by unfold span; omega)
  have hs : TRIO.srow (cap k L) ((cap k L).length-1) = 2 := by
    rw [hl]; unfold TRIO.srow; rw [← entry_eq,e2_of_col hv]; rfl
  have hp : par (cap k L) (TRIO.srow (cap k L) ((cap k L).length-1))
      ((cap k L).length-1) = some 0 := by
    rw [hs,hl,par,parent ht hc (by unfold size; omega) le_rfl (e0_of_col hv),climb,
      e2_of_col hv,e2_of_col hh]; rfl
  rw [expand_eq_gexp _ m (by rw [cap_size]; unfold size span; omega) (fun h => by
    have := h.1; rw [hl,← entry_eq,e0_of_col hv] at this; contradiction) hp,hs,hl]
  simp only [← entry_eq,e0_of_col hv,e1_of_col hv,e0_of_col hh,e1_of_col hh]
  rfl

structure Outline (M : Mat) (k m : Nat) (L : List (Mat × T)) : Prop where
  len : M.length = start k L m
  front : ∀ j < m, ∀ i < span k, col M (start k L j + i) =
    ((bcol i).1+j*2,(bcol i).2.1+j,(bcol i).2.2)
  tail : ∀ j < m, ∀ i < (pieces L).length, col M (start k L j + span k + i) =
    col (band (2+j*2) (j+1) L) i

theorem outline (ht : Sound L) (hc : Cons (cap k L) ρ) (m : Nat) :
    Outline (expand (cap k L) m) k m L := by
  classical
  rw [expanded ht hc]
  have hl : 0+size k L+1 = (cap k L).length := by simp [cap_size]
  have copy (j : Nat) (hj : j < m) (i : Nat) (hi : i < size k L) :
      col (TRIO.gexp (cap k L) 0 (size k L) 2 1 m) (start k L j+i) =
        (entry (cap k L) 0 i+j*2,entry (cap k L) 1 i +
          (if TRIO.le1 (cap k L) 0 i then j else 0),entry (cap k L) 2 i) := by
    have h := TRIO.gexp_getD_mir (d0 := 2) (d1 := 1) hl hj hi
    simpa only [col,start,Nat.zero_add,Nat.mul_one,← entry_eq] using h
  constructor
  · rw [TRIO.gexp_length hl,Nat.zero_add]; rfl
  · intro j hj i hi
    have hb : i < (cap k L).length := by rw [cap_size]; unfold size; omega
    have hu : TRIO.le1 (cap k L) 0 i := by
      rcases Nat.eq_zero_or_pos i with rfl|hp
      · exact TRIO.le1_refl hb
      refine ⟨by omega,hb,.single ((par1_iff _ hb).mp ?_)⟩
      rw [← par_take _ _ _ hi,front,Mlen_par1 hi hp]
    have he := front_col L hi
    rw [copy j hj i (by unfold size; omega),if_pos hu,← he,col_eq_entries]
  intro j hj i hi
  have hv := original_view k ht hc
  have hiff : TRIO.le1 (cap k L) 0 (span k+i) ↔ entry (cap k L) 0 (span k+i) = 2 := by
    constructor
    · intro hh
      rcases (hv.past (span k+i) (by omega) (by omega)).eq_or_lt with he|he
      · exact he.symm
      exact (hv.unlinked _ (by omega) (by omega) he hh).elim
    intro hh
    have hb : span k+i < (cap k L).length := by rw [cap_size]; unfold size; omega
    exact ⟨by omega,hb,.single ((par1_iff _ hb).mp (parent ht hc (by omega)
      (by unfold size; omega) hh))⟩
  rw [Nat.add_assoc,copy _ hj _ (by unfold size; omega),updated_col _ hi,← tail_col k hi,
    col_eq_entries,update]
  simp only [hiff]

namespace Outline
variable (h : Outline M k m L)
include h

theorem locate (ht : t < M.length) :
    ∃ j < m, ∃ q < size k L, t = start k L j + q := by
  have hp : 0 < size k L := by unfold size span; omega
  refine ⟨t / size k L,(Nat.div_lt_iff_lt_mul hp).mpr (by rw [h.len] at ht; exact ht),t % size k L,
    Nat.mod_lt _ hp,?_⟩
  rw [start,Nat.mul_comm,Nat.div_add_mod]

theorem head (hj : j < m) : col M (start k L j) = (j*2,j,0) := by
  simpa [bcol] using h.front j hj 0 (by unfold span; omega)

theorem root_lt (hj : j < m) : start k L j < M.length := by
  rw [h.len]; exact increasing _ _ hj

theorem view (ht : Sound L) (hc : Cons M ρ) (hj : j < m) :
    BandView M (start k L j+span k) (2+j*2) (j+1) L ρ := by
  have hg : start k L j+span k+(pieces L).length = start k L (j+1) := by
    rw [start_succ,size,Nat.add_assoc]
  apply of_cols _ (h.tail j hj) _ ht hc
  · rw [hg,h.len]; exact (increasing _ _).monotone hj
  rw [hg,h.len]
  intro hi
  rw [e0_of_col (h.head ((increasing _ _).lt_iff_lt.mp hi))]; omega

theorem positive (ht : Sound L) (hc : Cons M ρ) (hj : j < m) (hp : 0 < q)
    (hq : q < size k L) : j*2 < entry M 0 (start k L j+q) := by
  rcases Nat.lt_or_ge q (span k) with hq'|hq'
  · rw [e0_of_col (h.front j hj q hq')]; simp [bcol,hp.ne']
  have hv := h.view ht hc hj
  have := hv.past (start k L j+q) (by omega) (by unfold size at hq; omega)
  omega

theorem atomic (ht : Sound L) (hc : Cons M ρ) (hm : 0 < m) : Atomic M := by
  refine ⟨List.length_pos_iff.mp (by simpa using h.root_lt hm),?_⟩
  intro t ht' hl
  obtain ⟨j,hj,q,hq,rfl⟩ := h.locate hl
  rcases Nat.eq_zero_or_pos q with rfl|hp
  · rw [Nat.add_zero,e0_of_col (h.head hj)]
    by_cases hz : j = 0
    · simp [hz] at ht'
    omega
  exact (Nat.zero_le _).trans_lt (h.positive ht hc hj hp hq)

theorem block (ht : Sound L) (hc : Cons M ρ) (hj : j < m) :
    Layer M k (start k L j) j L ρ := by
  refine ⟨by rw [h.len,← start_succ]; exact (increasing _ _).monotone hj,
    h.head hj,fun q hp hq => ?_,h.view ht hc hj,?_,?_⟩
  · rw [h.front j hj q hq]; simp [bcol,hp.ne',Nat.add_comm 1 j]
  · rw [← start_succ,h.len]
    intro hi
    rw [h.head ((increasing _ _).lt_iff_lt.mp hi)]; congr 1; omega
  rw [← start_succ]
  intro t ht' hl
  obtain ⟨l,hl',q,hq,rfl⟩ := h.locate hl
  have hle : j+1 ≤ l := by
    by_contra! he
    have := (increasing k L).monotone (show l+1 ≤ j+1 by omega)
    rw [start_succ k L l] at this
    omega
  rcases Nat.eq_zero_or_pos q with rfl|hp
  · rw [Nat.add_zero,e0_of_col (h.head hl')]
    have := (increasing k L).lt_iff_lt.mp (show start k L (j+1) < start k L l by omega)
    omega
  have := h.positive ht hc hl' hp hq; omega

variable (ht : Sound L) (hc : Cons M ρ)
include ht hc

theorem edge (hj : j+1 < m) :
    upg M (start k L (j+1)) = some (offset (start k L j) k) := by
  have b := h.block ht hc hj
  rw [start_succ]
  apply (h.block ht hc (by omega : j < m)).upgradeEdge
  · rw [← start_succ]; exact b.root_lt
  · rw [← start_succ]; exact b.limit (Nat.zero_le _)
  · rw [← start_succ]; exact b.acol (Nat.zero_le _)

omit ht hc in
theorem clearRoot (hj : j < m) : isUpg M (start k L j) ≠ true := by
  rw [ne_eq,isUpg,List.any_eq_true]
  rintro ⟨t,_,hu⟩
  obtain ⟨a,_,_,he,_⟩ := upg_spec (show upg M t = some (start k L j) by simpa using hu)
  rw [h.head hj] at he
  simp at he

theorem clearFirst (hj : j < m) (hn : 0 < k ∨ j+1 = m) :
    isUpg M (offset (start k L j) 0) ≠ true := by
  rw [ne_eq,isUpg,List.any_eq_true]
  rintro ⟨t,hl,hu⟩
  have he : upg M t = some (offset (start k L j) 0) := by simpa using hu
  obtain ⟨l,hl',q,hq,rfl⟩ := h.locate (List.mem_range.mp hl)
  have b := h.block ht hc hl'
  have hh := (h.block ht hc hj).acol (Nat.zero_le k)
  rcases Nat.eq_zero_or_pos q with rfl|hp
  · rw [Nat.add_zero] at he
    cases l with
    | zero => exact (upg_e12 he).1 (e1_of_col (h.head hl'))
    | succ l =>
      rw [h.edge ht hc hl'] at he
      have hh' := Option.some.inj he
      rw [← hh',(h.block ht hc (show l < m by omega)).acol le_rfl] at hh
      simp at hh
      subst j; unfold offset at hh'; omega
  rcases Nat.lt_or_ge q (span k) with hg|hg
  · have hr : (q-1)%3 = 2 := by
      by_contra hn'
      have hv : entry M 2 (start k L l + q) = 1 := by
        rw [e2_of_col (b.part _ hp hg)]; simp [hn']
      exact (upg_e12 he).2 hv
    have hs : (q-1)/3 < k := by unfold span at hg; omega
    rw [show start k L l + q = offset (start k L l) ((q-1)/3)+2 by unfold offset; omega,
      b.upgradeD hs] at he
    have hh' := Option.some.inj he
    rw [← hh',b.acol hs] at hh
    simp at hh
    subst j; unfold offset at hh'; omega
  have hlo := b.view.safe _ _ (by omega) (by unfold size at hq; omega) he
  have hhi : offset (start k L j) 0 ≤ start k L (l+1) := by
    rw [start_succ]
    obtain ⟨_,_,_,_,h'⟩ := upg_spec he
    rcases h' with h'|⟨_,h'⟩ <;> omega
  rcases Nat.lt_or_ge l j with hlj|hlj
  · have := (increasing k L).monotone (show l+1 ≤ j by omega)
    unfold offset at *; omega
  have := (increasing k L).monotone hlj
  unfold offset span at hlo; omega

end Outline

#print axioms outline
#print axioms Outline.clearFirst
end Ytosk.Inverse.Layers
