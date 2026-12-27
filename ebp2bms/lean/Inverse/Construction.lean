import Inverse.Intervals

/-! # Standardness of the constructed (211) blocks, using only the BM4 order -/
namespace Ytosk.Inverse.Groups
open T Relation Forest Markers
open BMRank (rank)
open Principal (standard)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P : Mat} {k n : Nat} {x : T} {L : List (Mat × T)}
variable {D E N S : trio.State}

theorem strict_steps (hn : N.1 ≠ []) (hz : col N.1 (N.1.length-1) ≠ (0,0,0)) (i : Nat) :
    rank (trio.step N i) < rank (trio.step N (i+1)) := by
  rcases reflTransGen_iff_eq_or_transGen.mp (expansion_reach N (Nat.le_succ i)) with e|h
  · have he : (expand N.1 (i+1)).length = (expand N.1 i).length :=
      congrArg (fun X : trio.State => X.1.length) e
    obtain ⟨r,d,f,hl,hex,_⟩ := Tower.expansion_data
      ((sInvX_std' N.2.1).resolve_left N.2.2) hn hz
    unfold Lift.lastIdx at *
    rw [hex, hex, TRIO.gexp_length (by omega), TRIO.gexp_length (by omega), Nat.succ_mul] at he
    omega
  exact BMRank.lt h

theorem next_spec (D : trio.State) :
    ∃ N : trio.State, N.1 = D.1 ++ [(0,0,0)] ∧ rank N = Order.succ (rank D) := by
  obtain ⟨E,_,he⟩ := Snoc.upper D
  obtain ⟨N,hN,_⟩ := Common.realizes E (Order.succ_le_of_lt (BMRank.lt he))
  have hl : rank D < rank N := hN.symm ▸ Order.lt_succ _
  have hn : N.1 ≠ [] := by intro h; rw [BMRank.empty h] at hl; exact not_lt_zero hl
  have hz : col N.1 (N.1.length-1) = (0,0,0) := by
    by_contra h
    rw [BMRank.eqn N hn,Ordinal.lt_iSup_iff] at hl
    obtain ⟨i,hi⟩ := hl
    have hs : rank (trio.step N (i+1)) < rank N := BMRank.decrease ⟨hn,_,rfl⟩
    rw [hN,Order.lt_succ_iff] at hs
    exact (strict_steps hn h i).not_ge (hs.trans (Order.lt_succ_iff.mp hi))
  have hd : D = trio.step N 1 := Common.injective
    (Order.succ_injective (hN.symm.trans (Epsilon.last_zero hn hz)))
  refine ⟨N,?_,hN⟩
  have := List.length_pos_iff.mpr hn
  have hc : N.1[N.1.length-1] = (0,0,0) := by
    simpa [col,List.getD_eq_getElem?_getD,show N.1.length-1 < N.1.length by omega] using hz
  rw [hd]
  change N.1 = expand N.1 1 ++ _
  rw [expand_one,← hc,List.take_append_getElem,show N.1.length-1+1 = N.1.length by omega,
    List.take_length]

theorem piece_down (P : Mat) (he : standard (P ++ piece N.1)) (h : rank D ≤ rank N) :
    standard (P ++ piece D.1) := by
  induction N using WellFounded.induction bm4_wf with
  | h N ih =>
    rcases h.eq_or_lt with hh|hh
    · rwa [Common.injective hh]
    have hn : N.1 ≠ [] := by intro hz; rw [BMRank.empty hz] at hh; exact not_lt_zero hh
    have step (i : Nat) : standard (expand (P ++ piece N.1) i) :=
      ⟨.exp _ he.1,expand_ne_SRO he.1 _⟩
    by_cases hz : col N.1 (N.1.length-1) = (0,0,0)
    · apply ih (trio.step N 1) ⟨hn,1,rfl⟩ _ (Criterion.lex_le (Peel.at_zero (Peel.lex.mp hh) hn hz))
      have hh' := step 1
      rw [piece_zero _ hn hz] at hh'
      simpa [pieces] using hh'
    rw [BMRank.eqn N hn,Ordinal.lt_iSup_iff] at hh
    obtain ⟨i,hi⟩ := hh
    apply ih (trio.step N i) ⟨hn,i,rfl⟩ _ (Order.lt_succ_iff.mp hi)
    have hh' := step i
    rw [piece_step _ (Peel.move N hn hz)] at hh'
    exact hh'

def Copies (P : Mat) (N : trio.State) :=
  ∀ n, standard (P ++ pieces (List.replicate n (N.1,z)))

theorem copies_of_lt (he : standard (P ++ piece N.1)) (h : rank D < rank N) :
    Copies P D := by
  obtain ⟨E,hE,hr⟩ := next_spec D
  have hh := piece_down (D := E) P he (hr.symm ▸ Order.succ_le_of_lt h)
  have hx : P ++ piece E.1 = P ++ piece D.1 ++ [(3,0,0)] := by
    rw [hE]; simp [piece,TRIO.shiftr01,List.append_assoc]
  rw [hx] at hh
  intro n
  rw [← repeat_step]
  exact ⟨.exp _ hh.1,expand_ne_SRO hh.1 _⟩


theorem Copies.assemble (h : Copies P N) (hb : Bounded L N) : standard (P ++ pieces L) := by
  induction L generalizing P N with
  | nil => exact h 0
  | cons p L ih =>
    rcases p with ⟨M,x⟩
    obtain ⟨S,hS,hl⟩ := hb.1 (M,x) (by simp)
    change S.1 = M at hS
    subst M
    have hh := List.pairwise_cons.mp hb.2
    have hm : Bounded L S := by
      refine ⟨?_,hh.2⟩
      intro p hp
      obtain ⟨D,hD,_⟩ := hb.1 p (List.mem_cons_of_mem _ hp)
      refine ⟨D,hD,le_of_not_gt ?_⟩
      rw [Peel.lex,hD]; exact hh.1 p hp
    have hx : Copies P S := by
      rcases hl.eq_or_lt with e|e
      · rwa [Common.injective e]
      apply copies_of_lt (N := N) _ e
      simpa [pieces] using h 1
    rw [pieces_cons]
    apply ih _ hm
    intro n
    have hh' := hx (n+1)
    rw [List.replicate_succ,pieces_cons] at hh'
    exact hh'

theorem start_piece (h : rank D < rank (A k)) : standard (stem k ++ piece D.1) := by
  rw [BMRank.eqn (A k) (Forest.base (k+1)).1,Ordinal.lt_iSup_iff] at h
  obtain ⟨n,hn⟩ := h
  apply piece_down (N := B k n) _ _ (Order.lt_succ_iff.mp hn)
  have he : (B k (n+1)).1 = stem k ++ piece (B k n).1 := by
    rw [B_succ,← List.append_nil (push _ _)]
    change _ ++ pieces [] = _
    rw [← cons_chain _ _ z,Groups.chain,pieces_cons]; simp [pieces]
  rw [← he]; exact (B k (n+1)).2

theorem copies_start (h : rank D < rank (A k)) : Copies (stem k) D := by
  rw [BMRank.eqn (A k) (Forest.base (k+1)).1,Ordinal.lt_iSup_iff] at h
  obtain ⟨n,hn⟩ := h
  apply copies_of_lt (N := B k (n+1))
  · exact start_piece (BMRank.decrease ⟨(Forest.base (k+1)).1,_,rfl⟩)
  exact (Order.lt_succ_iff.mp hn).trans_lt (strict_steps (N := A k) (Forest.base (k+1)).1
    (by rw [Peel.upper,List.length_append,List.length_singleton,Nat.add_sub_cancel,
        show col (chunk k ++ [(3,1,0)]) (chunk k).length = (3,1,0) from
          Blocks.col_right _ [(3,1,0)] 0]; decide) n)

theorem chain_iff :
    standard (chain k L) ∧ TRIO.seqlex (chain k L) (A k).1 ↔
      ∃ n, Bounded L (B k n) := by
  constructor
  · rintro ⟨hs,hl⟩
    obtain ⟨n,_,hh⟩ := window (D := ⟨_,hs⟩) rfl (Peel.lex.mpr hl)
    exact ⟨n,hh⟩
  rintro ⟨n,hb⟩
  have hn : rank (B k n) < rank (A k) := BMRank.decrease ⟨(Forest.base (k+1)).1,n,rfl⟩
  refine ⟨(copies_start hn).assemble hb,?_⟩
  rw [Peel.upper,chunk_eq,Groups.chain,List.append_assoc,TRIO.seqlex_append_cancel]
  cases L with
  | nil => exact TRIO.seqlex_nil_iff.mpr (by simp)
  | cons p L =>
    obtain ⟨D,hD,_⟩ := hb.1 p (by simp)
    rcases p with ⟨M,x⟩
    change D.1 = M at hD
    have h0 := Principal.head D
    rw [hD] at h0
    refine .inr ⟨rfl,?_⟩
    cases M with
    | nil =>
      cases L with
      | nil => exact TRIO.seqlex_nil_iff.mpr (by simp)
      | cons => exact .inl (Or.inl (by decide))
    | cons a M =>
      change a = (0,0,0) at h0
      subst a
      exact .inl (by simp [TRIO.collt])

#print axioms next_spec
#print axioms chain_iff
end Ytosk.Inverse.Groups
