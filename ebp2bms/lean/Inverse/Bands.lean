import Inverse.Suffix

/-! # The inserted forests in a row-two expansion -/
namespace Ytosk.Inverse.Groups
open T Relation Forest Markers
open Stack (Tree)
variable {N M P : Mat} {d r i j a b k : Nat} {ρ : Valn} {L : List (Mat × T)}

def band (d r : Nat) (L : List (Mat × T)) : Mat :=
  L.flatMap fun p => (d,r,1) :: TRIO.shiftr01 (d+1) 0 p.1

theorem original (L : List (Mat × T)) : band 2 1 L = pieces L := rfl

theorem band_length (d r : Nat) (L : List (Mat × T)) : (band d r L).length = (pieces L).length := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    unfold band pieces at *
    simp only [List.flatMap_cons,List.length_append,List.length_cons,piece,TRIO.shiftr01,
      List.length_map]
    exact congrArg (_ + ·) ih

theorem band_step (d r : Nat) (P : Mat) (M : Mat) (x : T) (L : List (Mat × T)) :
    P ++ band d r ((M,x)::L) = slice d (P ++ [(d,r,1)]) M ++ band d r L := by
  rw [slice_shift,List.append_assoc,List.append_assoc]
  simp [band]

theorem Block.noLink (h : Block N P M d r) (hi : P.length ≤ i)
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

structure BandView (N : Mat) (a d r : Nat) (L : List (Mat × T)) (ρ : Valn) : Prop where
  safe : ∀ j i, a ≤ j → j < a+(pieces L).length → upg N j = some i → a ≤ i
  past : ∀ i, a ≤ i → i < a+(pieces L).length → d ≤ entry N 0 i
  hits : ∀ i, i ∈ starts a L ↔ a ≤ i ∧ i < a+(pieces L).length ∧ entry N 0 i = d
  cols : ∀ i ∈ starts a L, col N i = (d,r,1)
  unlinked : ∀ i, a ≤ i → i < a+(pieces L).length → d < entry N 0 i → ¬TRIO.le1 N 0 i
  sums : (starts a L).map (rootsValue N ρ) = L.map Prod.snd

theorem piece_len (M : Mat) (x : T) (L : List (Mat × T)) :
    (pieces ((M,x)::L)).length = M.length+1+(pieces L).length := by
  simp [pieces,piece,TRIO.shiftr01]; omega

theorem band_view (he : N.take (P.length+(pieces L).length) = P ++ band d r L)
    (hs : P.length+(pieces L).length ≤ N.length)
    (hn : P.length+(pieces L).length < N.length → entry N 0 (P.length+(pieces L).length) = d)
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
    have he' : N.take (R.length+(pieces L).length) = R ++ band d r L := he
    have hv := ih he' hs hn (fun p hp => ht p (by simp [hp]))
    have hb : Block N Q M d r := by
      refine ⟨by omega,?_,by omega,?_,Tower.inv hm,?_⟩
      · rw [← hr,← Nat.min_eq_left (Nat.le_add_right R.length (pieces L).length),← List.take_take,
          he',List.take_left]
      · rw [hq']; exact (Blocks.col_right P [(d,r,1)] 0)
      rw [← hr]
      intro hg
      cases L with
      | nil => exact hn hg
      | cons p L =>
        have hi : R.length < R.length+(pieces (p::L)).length := by
          rcases p with ⟨M,x⟩; rw [piece_len]; omega
        rw [← entry_take _ _ hi,he']
        exact e0_of_col (show col (R ++ band d r (p::L)) R.length = (d,r,1) from
          Blocks.col_right R (band d r (p::L)) 0)
    have hrow : ∀ i, P.length < i → i < R.length → d < entry N 0 i := by
      intro i hi hi'
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show Q.length ≤ i by omega)
      rw [hb.at_row (by omega)]; omega
    have hedge := hb.at_edge
    rw [hq'] at hedge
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
      · exact hb.after (by omega) (by omega)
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
        exact hb.noLink (by omega) (by omega)
      exact hv.unlinked _ h hi' hg
    · have hh := hb.value hm hc
      rw [hq'] at hh
      rw [starts,List.map_cons,hv'.sums,List.map_cons]
      exact congrArg (· :: L.map Prod.snd) hh

theorem of_cols (hs : a+(pieces L).length ≤ N.length)
    (he : ∀ i, i < (pieces L).length → col N (a+i) = col (band d r L) i)
    (hn : a+(pieces L).length < N.length → entry N 0 (a+(pieces L).length) = d)
    (ht : Sound L) (hc : Cons N ρ) : BandView N a d r L ρ := by
  have hh : (N.take a).length = a := by simp; omega
  have he' : N.take ((N.take a).length+(pieces L).length) = N.take a ++ band d r L := by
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
      show i-a < (band d r L).length by rw [band_length]; omega,hh] using hv
  have hv := band_view he' (by rwa [hh]) (by rwa [hh]) ht hc
  rwa [hh] at hv

def update (j : Nat) (p : Nat × Nat × Nat) :=
  (p.1+j*2,p.2.1+(if p.1 = 2 then j else 0),p.2.2)

theorem updated (j : Nat) (L : List (Mat × T)) :
    band (2+j*2) (j+1) L = (pieces L).map (update j) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    unfold pieces band at *
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,ih]
    congr 1
    simp [piece,TRIO.shiftr01,Function.comp_def,update,Nat.add_comm 1 j]
    intros; omega

theorem updated_col (j : Nat) (hi : i < (pieces L).length) :
    col (band (2+j*2) (j+1) L) i = update j (col (pieces L) i) := by
  rw [updated]
  simp [col,List.getD_eq_getElem?_getD,hi]

#print axioms band_view
end Ytosk.Inverse.Groups
