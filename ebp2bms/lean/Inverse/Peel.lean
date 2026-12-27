import Inverse.Fixed

/-! # Removing a whole outer block from a standard matrix -/
namespace Ytosk.Inverse.Peel
open T Relation Forest Markers
open BMRank (rank)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {D E N : trio.State} {M P Q : Mat} {k n : Nat}

theorem lex : rank D < rank E ↔ TRIO.seqlex D.1 E.1 :=
  ⟨fun h => by by_contra he; exact h.not_ge (Criterion.lex_le he),
   fun h => lt_of_not_ge fun he => Criterion.not_lex he h⟩

theorem form (k : Nat) (M : Mat) : push k M = chunk k ++ TRIO.shiftr01 3 0 M := by
  simp [push,shift,Graft.graft,TRIO.shiftr01,Function.comp_def,Lift.up]

theorem compare (k : Nat) :
    TRIO.seqlex (push k P) (push k Q) ↔ TRIO.seqlex P Q := by
  rw [form,form,TRIO.seqlex_append_cancel,TRIO.seqlex_shiftr01]

theorem unique (h : push k P = push k Q) : P = Q := by
  rcases TRIO.seqlex_total P Q with he|hl|hl
  · exact he
  · have := (compare k).mpr hl; rw [h] at this; exact (seqlex_irrefl _ this).elim
  · have := (compare k).mpr hl; rw [h] at this; exact (seqlex_irrefl _ this).elim

theorem single (k : Nat) (hn : M ≠ []) :
    expand (push k M) 1 = push k (expand M 1) := by
  have := List.length_pos_iff.mpr hn
  rw [expand_one,expand_one,form,form,List.take_append]
  simp [TRIO.shiftr01,List.take_of_length_le (by omega :
    (chunk k).length ≤ (chunk k).length+M.length-1),show (chunk k).length+M.length-1 -
    (chunk k).length = M.length-1 by omega,List.map_take]

theorem prior_zero : ∀ {P Q : Mat}, TRIO.seqlex P (Q ++ [(0,0,0)]) → ¬ TRIO.seqlex Q P
  | [],Q,_ => by cases Q <;> simp
  | a::P,[],h => by
    simp [TRIO.collt] at h
    rcases h with ⟨_,h⟩
    cases P <;> simp at h
  | a::P,b::Q,h => by
    rw [List.cons_append,TRIO.seqlex_cons_cons] at h
    rw [TRIO.seqlex_cons_cons]
    intro hh
    rcases h with h|⟨rfl,h⟩ <;> rcases hh with hh|⟨hh,h'⟩
    · simp only [TRIO.collt] at h hh; omega
    · subst b; simp [TRIO.collt] at h
    · simp [TRIO.collt] at hh
    exact prior_zero h h'

theorem at_zero (he : TRIO.seqlex P M) (hn : M ≠ [])
    (hz : col M (M.length-1) = (0,0,0)) : ¬ TRIO.seqlex (expand M 1) P := by
  have hl := List.length_pos_iff.mpr hn
  rw [expand_one]
  apply prior_zero
  have hc : M[M.length-1] = (0,0,0) := by
    simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
  rw [← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,List.take_length]
  exact he

theorem move (N : trio.State) (hn : N.1 ≠ [])
    (hz : col N.1 (N.1.length-1) ≠ (0,0,0)) : Third.Moves N.1 := by
  have hi := (sInvX_std' N.2.1).resolve_left N.2.2
  have hl := List.length_pos_iff.mpr hn
  obtain ⟨r,hr⟩ := parLast_of hi.e00 hi.r01 hi.r12 hz
  have := par_lt _ _ _ _ hr
  exact ⟨by omega,r,hr⟩

theorem below (hd : D.1 = push k M) (he : E.1 = push k N.1) (hr : rank D ≤ rank E) :
    ∃ S : trio.State, S.1 = M ∧ rank S ≤ rank N := by
  induction N using WellFounded.induction bm4_wf generalizing E with
  | h N ih =>
    rcases hr.eq_or_lt with hh|hh
    · have hde := Common.injective hh
      exact ⟨N,unique (he.symm.trans (hde ▸ hd)),le_rfl⟩
    have hl := lex.mp hh
    rw [hd,he,compare] at hl
    have hn : N.1 ≠ [] := by intro h; rw [h] at hl; cases M <;> simp at hl
    have step (i : Nat) (hi : (trio.step E i).1 = push k (trio.step N i).1)
        (hr' : rank D ≤ rank (trio.step E i)) : ∃ S : trio.State, S.1 = M ∧ rank S ≤ rank N := by
      have hn' : trio.Rel (trio.step N i) N := ⟨hn,i,rfl⟩
      obtain ⟨S,hs,hb⟩ := ih _ hn' hi hr'
      exact ⟨S,hs,hb.trans (BMRank.decrease hn').le⟩
    by_cases hz : col N.1 (N.1.length-1) = (0,0,0)
    · have hi : (trio.step E 1).1 = push k (trio.step N 1).1 := by
        change expand E.1 1 = _
        rw [he,single k hn]; rfl
      apply step 1 hi
      apply Criterion.lex_le
      rw [hi,hd,compare]
      exact at_zero hl hn hz
    have hn' : E.1 ≠ [] := by intro h; rw [BMRank.empty h] at hh; exact not_lt_of_ge zero_le hh
    rw [BMRank.eqn E hn',Ordinal.lt_iSup_iff] at hh
    obtain ⟨i,hi⟩ := hh
    refine step i ?_ (Order.lt_succ_iff.mp hi)
    change expand E.1 i = _
    rw [he,Third.push_step k _ (move N hn hz)]; rfl


theorem upper (k : Nat) : (A k).1 = chunk k ++ [(3,1,0)] := by
  change expand SRO (k+1) = _
  rw [expand_SRO_eq,Nat.add_comm 1]
  have hh : bcol (width k) = (3,1,0) := by
    simp [bcol,show width k ≠ 0 by unfold width; omega,
      show (width k-1)%3 = 2 by unfold width; omega]
  change Mlen (width k+1) = _
  rw [Mlen,List.range_succ,List.map_append,List.map_singleton,hh]; rfl

theorem window (hd : D.1 = push k M) (hz : col M 0 = (0,0,0)) :
    ∃ n, rank (B k n) < rank D ∧ rank D ≤ rank (B k (n+1)) := by
  have hu : rank D < rank (A k) := by
    rw [lex,hd,upper,form,TRIO.seqlex_append_cancel]
    cases M with
    | nil => simp [TRIO.shiftr01]
    | cons a M =>
      change a = (0,0,0) at hz
      subst a
      exact .inl (by unfold TRIO.collt; simp : TRIO.collt (3,0,0) (3,1,0))
  have hn : D.1 ≠ [] := by rw [hd,form]; simp [(chunk_atom k).1]
  rw [BMRank.eqn (A k) (Forest.base (k+1)).1,Ordinal.lt_iSup_iff] at hu
  have hx : ∃ n, rank D ≤ rank (B k (n+1)) := by
    obtain ⟨n,hh⟩ := hu
    exact ⟨n,(Order.lt_succ_iff.mp hh).trans (BMRank.le (expansion_reach (A k) (Nat.le_succ n)))⟩
  classical
  refine ⟨Nat.find hx,?_,Nat.find_spec hx⟩
  generalize he : Nat.find hx = i
  cases i with
  | zero => rw [BMRank.empty (B_zero k)]; exact BMRank.pos hn
  | succ i => exact lt_of_not_ge (Nat.find_min hx (by omega : i < Nat.find hx))

theorem remove (hd : D.1 = push k M) (hz : col M 0 = (0,0,0)) :
    ∃ (N : trio.State) (n : Nat), N.1 = M ∧ rank N ≤ rank (B k (n+1)) ∧ rank (B k (n+1)) < rank D ∨
      N.1 = M ∧ M = [] := by
  obtain ⟨n,hn,hb⟩ := window hd hz
  obtain ⟨S,hs,hr⟩ := below hd (B_succ k n) hb
  cases n with
  | succ n => exact ⟨S,n,.inl ⟨hs,hr,hn⟩⟩
  | zero =>
    rw [BMRank.empty (B_zero k)] at hr
    exact ⟨S,0,.inr ⟨hs,by rw [← hs]; by_contra he; exact hr.not_gt (BMRank.pos he)⟩⟩

theorem earlier (hd : D.1 = push k M) (hz : col M 0 = (0,0,0)) (hn : M ≠ []) :
    ∃ N : trio.State, N.1 = M ∧ TransGen trio.Rel N D ∧
      ∃ n, ReflTransGen trio.Rel N (B k (n+1)) ∧ TransGen trio.Rel (B k (n+1)) D := by
  obtain ⟨N,n,⟨he,hr,hb⟩|⟨_,he⟩⟩ := remove hd hz
  · refine ⟨N,he,BMRank.rank_lt_iff.mp (hr.trans_lt hb),n,?_,BMRank.rank_lt_iff.mp hb⟩
    rcases hr.eq_or_lt with hh|hh
    · rw [Common.injective hh]
    exact (BMRank.rank_lt_iff.mp hh).to_reflTransGen
  contradiction

theorem ready (hd : D.1 = push k M) (hz : col M 0 = (0,0,0)) (h : Fixed.Regular M)
    (ih : Earlier D) : Snoc.Ready D.1 := by
  obtain ⟨N,he,hr,n,hle,hlt⟩ := earlier hd hz h.atomic.1
  subst M
  have hb := ih _ hlt
  have he : evaluate N.1 ≤ evaluate (B k (n+1)).1 := hb.cut.upper hle
  rw [value] at he
  exact h.ready (ih _ hr) (he.trans_lt (seq_lt_top _ _)) hd ih

/-- These tests only use columns of the suffix. -/
def Reducible (M : Mat) : Prop :=
  ∃ k P, M = push k P ∧ col P 0 = (0,0,0) ∧ Fixed.Regular P

theorem complete_of_core (h : ∀ D : trio.State, Earlier D → Limit.Core D →
    (∀ k, D ≠ A k) → (∀ k n, D ≠ B k (n+1)) → ¬ Reducible D.1 → Snoc.Ready D.1) :
    Complete := by
  apply Third.complete_of_core
  intro D ih hc ha hb
  by_cases he : Reducible D.1
  · obtain ⟨k,P,hP,hz,hr⟩ := he
    exact ready hP hz hr ih
  exact h D ih hc ha hb he


#print axioms below
#print axioms earlier
#print axioms ready
#print axioms complete_of_core
end Ytosk.Inverse.Peel
