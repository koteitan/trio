import Inverse.VaultFilter

/-! # Expansion of the final 111 after a full list of 211 groups at any height -/
namespace Ytosk.Inverse.Incline
open T Relation Groups Forest
open Third (offset span)
open Layers (start unit start_succ increasing start_zero)
open Principal (standard)
variable {M N : Mat} {k m j q i p t a r d : Nat} {L : List (Mat × T)} {ρ : Valn}

theorem of_cols (hs : a+(pieces L).length ≤ N.length)
    (he : ∀ i, i < (pieces L).length → col N (a+i) = col (Groups.band d r L) i)
    (hn : a+(pieces L).length < N.length → entry N 0 (a+(pieces L).length) ≤ d)
    (ht : Sound L) (hc : Cons N ρ) : BandView N a d r L ρ := by
  have hh : (N.take a).length = a := by simp; omega
  have he' : N.take ((N.take a).length+(pieces L).length) = N.take a ++ Groups.band d r L := by
    rw [hh]
    apply List.ext_getElem (by simp [hh,band_length]; omega)
    intro i hi hi'
    rw [List.getElem_take]
    rw [List.length_take] at hi
    by_cases hx : i < a
    · rw [List.getElem_append_left (by omega),List.getElem_take]
    rw [List.getElem_append_right (by omega)]
    have hv := he (i-a) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at hv
    simpa [col,List.getD_eq_getElem?_getD,show i < N.length by omega,
      show i-a < (Groups.band d r L).length by rw [band_length]; omega,hh] using hv
  have hv := Vault.OpenBand.band_view he' (by rwa [hh]) (by rwa [hh]) ht hc
  rwa [hh] at hv

def update (j : Nat) (p : Nat × Nat × Nat) :=
  (p.1+j,p.2.1+(if p.1 = 2 then j else 0),p.2.2)

theorem updated (j : Nat) (L : List (Mat × T)) :
    Groups.band (2+j) (j+1) L = (pieces L).map (update j) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    unfold pieces Groups.band at *
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,ih]
    congr 1
    simp [piece,TRIO.shiftr01,Function.comp_def,update,Nat.add_comm 1 j]
    intros; omega

theorem updated_col (j : Nat) (hi : i < (pieces L).length) :
    col (Groups.band (2+j) (j+1) L) i = update j (col (pieces L) i) := by
  rw [updated]
  simp [col,List.getD_eq_getElem?_getD,hi]


def cap (k : Nat) (L : List (Mat × T)) : Mat := Groups.chain k L ++ [(1,1,1)]


open Layers (stem_size chain_size)
theorem cap_size (k : Nat) (L : List (Mat × T)) : (cap k L).length = Layers.size k L + 1 := by
  rw [cap,List.length_append,chain_size]; rfl

theorem cap_last (k : Nat) (L : List (Mat × T)) : col (cap k L) (Layers.size k L) = (1,1,1) := by
  rw [← chain_size]; exact Blocks.col_right _ [(1,1,1)] 0

theorem front (L : List (Mat × T)) (k : Nat) :
    (cap k L).take (span k) = Mlen (span k) := by
  have he : Markers.width k-1 = span k := by unfold Markers.width span; omega
  rw [cap,Groups.chain,List.append_assoc,← stem_size k,List.take_left]
  rw [stem_size,stem,he]

theorem front_col (L : List (Mat × T)) (hi : i < span k) :
    col (cap k L) i = bcol i := by rw [← col_take _ hi,front,Mlen_col hi]

theorem tail_col (k : Nat) (hi : i < (pieces L).length) :
    col (cap k L) (span k+i) = col (pieces L) i := by
  rw [← col_take _ (by rw [chain_size,Layers.size]; omega : span k+i < (Groups.chain k L).length),
    cap,List.take_left,Groups.chain,← stem_size k,Blocks.col_right]


theorem expanded (ht : Sound L) (hc : Cons (cap k L) ρ) (m : Nat) :
    expand (cap k L) m = TRIO.gexp (cap k L) 0 (Layers.size k L) 1 1 m := by
  have hl : (cap k L).length-1 = Layers.size k L := by simp [cap_size]
  have hv := cap_last k L
  have hh : col (cap k L) 0 = (0,0,0) := front_col _ (by unfold span; omega)
  have hs : TRIO.srow (cap k L) ((cap k L).length-1) = 2 := by
    rw [hl]; unfold TRIO.srow; rw [← entry_eq,e2_of_col hv]; rfl
  have hp₀ : par (cap k L) 0 (Layers.size k L) = some 0 := by
    rw [par0_spec,e0_of_col hv,e0_of_col hh]
    refine ⟨by unfold Layers.size span;omega,by decide,?_⟩
    intro t ht' ht''
    by_cases hu : t < span k
    · rw [← entry_take _ _ hu,front];exact Mlen_e0_pos hu ht'
    have h := of_cols (d:=2) (r:=1) (L:=L) (by rw [cap_size,Layers.size]; omega : span k+(pieces L).length ≤ (cap k L).length)
      (fun _ hi => tail_col k hi) (fun _ => (e0_of_col hv).le.trans (by decide : 1 ≤ 2)) ht hc
    exact (by decide : 1 ≤ 2).trans (h.past _ (by omega) ht'')
  have hp : par (cap k L) (TRIO.srow (cap k L) ((cap k L).length-1))
      ((cap k L).length-1) = some 0 := by
    rw [hs,hl,par,par,hp₀,climb,if_pos (by rw [e1_of_col hh,e1_of_col hv];decide),
      climb,if_pos (by rw [e2_of_col hh,e2_of_col hv];decide)]
  rw [expand_eq_gexp _ m (by rw [cap_size]; unfold Layers.size span; omega) (fun h => by
    have := h.1; rw [hl,← entry_eq,e0_of_col hv] at this; contradiction) hp,hs,hl]
  simp only [← entry_eq,e0_of_col hv,e1_of_col hv,e0_of_col hh,e1_of_col hh]
  rfl

structure Outline (M : Mat) (k m : Nat) (L : List (Mat × T)) : Prop where
  len : M.length = start k L m
  front : ∀ j < m, ∀ i < span k, col M (start k L j + i) =
    ((bcol i).1+j,(bcol i).2.1+j,(bcol i).2.2)
  tail : ∀ j < m, ∀ i < (pieces L).length, col M (start k L j + span k + i) =
    col (Groups.band (2+j) (j+1) L) i

theorem outline (ht : Sound L) (hc : Cons (cap k L) ρ) (m : Nat) :
    Outline (expand (cap k L) m) k m L := by
  classical
  rw [expanded ht hc]
  have hl : 0+Layers.size k L+1 = (cap k L).length := by simp [cap_size]
  have copy (j : Nat) (hj : j < m) (i : Nat) (hi : i < Layers.size k L) :
      col (TRIO.gexp (cap k L) 0 (Layers.size k L) 1 1 m) (start k L j+i) =
        (entry (cap k L) 0 i+j,entry (cap k L) 1 i +
          (if TRIO.le1 (cap k L) 0 i then j else 0),entry (cap k L) 2 i) := by
    have h := TRIO.gexp_getD_mir (d0 := 1) (d1 := 1) hl hj hi
    simpa only [col,start,Nat.zero_add,Nat.mul_one,← entry_eq] using h
  constructor
  · rw [TRIO.gexp_length hl,Nat.zero_add]; rfl
  · intro j hj i hi
    have hb : i < (cap k L).length := by rw [cap_size]; unfold Layers.size; omega
    have hu : TRIO.le1 (cap k L) 0 i := by
      rcases Nat.eq_zero_or_pos i with rfl|hp
      · exact TRIO.le1_refl hb
      refine ⟨by omega,hb,.single ((par1_iff _ hb).mp ?_)⟩
      rw [← par_take _ _ _ hi,front,Mlen_par1 hi hp]
    have he := front_col L hi
    rw [copy j hj i (by unfold Layers.size; omega),if_pos hu,← he,col_eq_entries]
  intro j hj i hi

  have hv := of_cols (d:=2) (r:=1) (L:=L)
    (by rw [cap_size,Layers.size]; omega : span k+(pieces L).length ≤ (cap k L).length)
    (fun _ hi => tail_col k hi) (fun _ => (e0_of_col (cap_last k L)).le.trans (by decide : 1 ≤ 2)) ht hc
  have hiff : TRIO.le1 (cap k L) 0 (span k+i) ↔ entry (cap k L) 0 (span k+i) = 2 := by
    constructor
    · intro hh
      rcases (hv.past (span k+i) (by omega) (by omega)).eq_or_lt with he|he
      · exact he.symm
      exact (hv.unlinked _ (by omega) (by omega) he hh).elim
    intro hh
    have hb : span k+i < (cap k L).length := by rw [cap_size]; unfold Layers.size; omega
    refine ⟨by omega,hb,.single ((par1_iff _ hb).mp ?_)⟩
    have h2 : 2 ≤ span k := by unfold span;omega
    have hm : col (cap k L) (span k+i) = (2,1,1) := hv.cols _ ((hv.hits _).mpr ⟨by omega,by omega,hh⟩)
    have ha : col (cap k L) (span k-1) = (1,1,1) := by
      rw [front_col _ (by omega)]
      simp [bcol,show span k-1 ≠ 0 by omega,show (span k-1-1)%3 = 0 by unfold span; omega]
    have h0 : col (cap k L) 0 = (0,0,0) := front_col _ (by omega)
    have hp : par (cap k L) 0 (span k+i) = some (span k-1) := by
      rw [par0_spec,hh,e0_of_col ha]
      exact ⟨by omega,by decide,fun t ht ht' => hv.past t (by omega) (by omega)⟩
    have hp' : par (cap k L) 0 (span k-1) = some 0 := by
      rw [par0_spec,e0_of_col ha,e0_of_col h0]
      refine ⟨by omega,by decide,fun t ht ht' => ?_⟩
      rw [← entry_take _ _ (by omega : t < span k),front]
      exact Mlen_e0_pos (by omega) ht
    rw [par,hp,climb,e1_of_col ha,e1_of_col hm,if_neg (by simp),hp']
    cases hhx : span k+i with
    | zero => omega
    | succ => rw [climb,e1_of_col h0,if_pos (by simp)]
  rw [Nat.add_assoc,copy _ hj _ (by unfold Layers.size; omega),updated_col _ hi,← tail_col k hi,
    col_eq_entries,update]
  simp only [hiff]


namespace Outline
variable (h : Outline M k m L)
include h

theorem locate (ht : t < M.length) :
    ∃ j < m, ∃ q < Layers.size k L, t = start k L j + q := by
  have hp : 0 < Layers.size k L := by unfold Layers.size span; omega
  refine ⟨t / Layers.size k L,(Nat.div_lt_iff_lt_mul hp).mpr (by rw [h.len] at ht; exact ht),t % Layers.size k L,
    Nat.mod_lt _ hp,?_⟩
  rw [start,Nat.mul_comm,Nat.div_add_mod]

theorem head (hj : j < m) : col M (start k L j) = (j,j,0) := by
  simpa [bcol] using h.front j hj 0 (by unfold span; omega)

theorem root_lt (hj : j < m) : start k L j < M.length := by
  rw [h.len]; exact increasing _ _ hj

theorem view (ht : Sound L) (hc : Cons M ρ) (hj : j < m) :
    BandView M (start k L j+span k) (2+j) (j+1) L ρ := by
  have hg : start k L j+span k+(pieces L).length = start k L (j+1) := by
    rw [start_succ,Layers.size,Nat.add_assoc]
  apply of_cols _ (h.tail j hj) _ ht hc
  · rw [hg,h.len]; exact (increasing _ _).monotone hj
  rw [hg,h.len]
  intro hi
  rw [e0_of_col (h.head ((increasing _ _).lt_iff_lt.mp hi))]; omega

theorem positive (ht : Sound L) (hc : Cons M ρ) (hj : j < m) (hp : 0 < q)
    (hq : q < Layers.size k L) : j < entry M 0 (start k L j+q) := by
  rcases Nat.lt_or_ge q (span k) with hq'|hq'
  · rw [e0_of_col (h.front j hj q hq')]; simp [bcol,hp.ne']
  have hv := h.view ht hc hj
  have := hv.past (start k L j+q) (by omega) (by unfold Layers.size at hq; omega)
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


end Outline
#print axioms outline
end Ytosk.Inverse.Incline

