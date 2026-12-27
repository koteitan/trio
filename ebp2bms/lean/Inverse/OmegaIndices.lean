import Inverse.OmegaLayers
import Ytosk.V3T0H10Core
import Ytosk.V3SibCol
import Ytosk.V3AC2Root
import Ytosk.V3Top

/-! # Exact column subscripts up to the first infinite successor -/
namespace Ytosk.Inverse.Index.Strip
open T Relation
variable {M P : Mat} {i j k r L p n q d e : Nat} {F : Nat → Prop}
variable {ρ : Valn} {rk : Bool → Nat → Nat} {x y a b c s : T}
open BMRank (rank value Correct)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Googology.Goals
variable {A B : trio.State} {f : Nat → Nat} {m : Nat}
open Term (exbOT exbOT_wf)
open Extension (next omegaIndex)
variable {α : exbOT.State}
open OmegaTower (base len spine)
open Levels

/-- The first child under the row-1 parent also carries a mark, even
when the upgrade points to the next column outside the current branch. -/
theorem upgrade_start (hs : SInvX M) (hi : i < M.length) (hu : upg M i = some k) :
    ∃ p d, par M 1 i = some p ∧ par M 0 d = some p ∧ Anc0 M d i ∧
      entry M 1 d = entry M 1 i ∧ entry M 2 d = 1 := by
  obtain ⟨p,hp,hk,he,ha⟩ := upg_facts hu
  have h2 : entry M 2 k = 1 := by have := upg_target_e2 hu;have := hs.z2 k;omega
  rcases ha with ha|ha
  · obtain ⟨d,hd,had⟩ := anc0_child (anc0_of_par M _ _ _ hp) (par_lt _ _ _ _ hp).ne
    have h1 := par1_between hp d had (par_lt _ _ _ _ hd)
    have h1' := T0H10Core.par1_row_eq_succ hs.r1s hp
    have := hs.r1s _ _ hd
    refine ⟨p,d,hp,hd,had,by omega,?_⟩
    have hl := had.le
    have hh := AC2.sib_le_lt hs.toSInv.sibDec
      (mem_children_iff.mpr ⟨hl.trans_lt hi,hd⟩)
      (mem_children_iff.mpr ⟨upg_lt hi hu,hk⟩) (by omega)
    rw [colLe,col_eq_entries,col_eq_entries,hs.r0p _ _ hd,hs.r0p _ _ hk] at hh
    have := hs.z2 d
    simp only [lt_self_iff_false,true_and,false_or] at hh
    omega
  exact ⟨p,k,hp,hk,ha.1,he,h2⟩

theorem Track.walk (h : Track M m f) (hi : i < M.length) (ha : Anc0 M d i)
    (hd : 0 < f d) (he : ∀ j, Anc0 M d j → Anc0 M j i → entry M 1 d ≤ entry M 1 j) :
    0 < f i ∧ entry M 1 d = entry M 1 i ∧
      (i = d ∨ ∀ j, par M 0 i = some j → entry M 1 j = entry M 1 i) := by
  induction ha with
  | refl => exact ⟨hd,rfl,.inl rfl⟩
  | @step j i hp ha ih =>
    obtain ⟨hh,h1,_⟩ := ih ((par_lt _ _ _ _ hp).trans hi)
      (fun k hk hu => he k hk (.step hp hu))
    obtain ⟨h2,_,hf,_⟩ := h.edge hi hp hh (h1 ▸ he _ (.step hp ha) (.refl _))
    refine ⟨hf,h1.trans h2,.inr ?_⟩
    intro u hu
    rw [hp] at hu
    cases hu;exact h2

def High (M : Mat) (i : Nat) := entry M 2 i = 1 ∨ ∃ k, upg M i = some k

theorem Track.active (h : Track M m f) (hs : SInvX M) (hJ : RowJ M)
    (hi : i < M.length) (hu : High M i) :
    0 < f i ∧ ∀ j, par M 0 i = some j → entry M 1 j ≤ entry M 1 i := by
  rcases hu with hh|⟨k,hk⟩
  · exact ⟨h.start hi hh,fun j => hJ i j (by omega)⟩
  obtain ⟨p,d,hp,hd,ha,h1,h2⟩ := upgrade_start hs hi hk
  have hl := par_lt _ _ _ _ hd
  have hw := h.walk hi ha (h.start (ha.le.trans_lt hi) h2) (fun j hj hj' => by
    rw [h1];exact par1_between hp _ hj' (hl.trans_le hj.le))
  refine ⟨hw.1,fun j hj => ?_⟩
  rcases hw.2.2 with rfl|hh
  · exact hJ _ _ (by omega) hj
  exact (hh j hj).le

theorem Track.step (h : Track M m f) (hs : SInvX M) (hJ : RowJ M)
    (hj : j < M.length) (hp : par M 0 j = some i) (hi : High M i) (hu : High M j) :
    f j < f i := by
  exact (h.edge hj hp (h.active hs hJ ((par_lt _ _ _ _ hp).trans hj) hi).1
    ((h.active hs hJ hj hu).2 i hp)).2.2.2

theorem subscript (h : Track M m f) (hs : SInvX M) (hJ : RowJ M)
    (hc : Cons M ρ) (hr : Rk M rk) (hi : i < M.length) :
    (High M i ∧ ρ.v i = wT) ∨ (¬ High M i ∧ ρ.v i = natT (entry M 1 i)) := by
  induction i using (measure (rk false)).wf.induction with
  | h i ih =>
    by_cases he : entry M 1 i = 0
    · right
      refine ⟨?_,by rw [(hc i hi).2,vRhs,if_pos he,he];rfl⟩
      simp [High,hs.r12 i he,upg,he]
    obtain ⟨p,hp⟩ := par1_exists hs.e00 hs.r01 (j := i) (by omega)
    obtain ⟨hp',hu,_⟩ := (hr i hi).2.2 he
    have hv : ρ.v p = natT (entry M 1 p) := by
      rcases ih p (hp' p hp) ((par_lt _ _ _ _ hp).trans hi) with h'|h'
      · have := (h.active hs hJ ((par_lt _ _ _ _ hp).trans hi) h'.1).1
        have := h.cold hi hp;omega
      exact h'.2
    rw [(hc i hi).2,vRhs,if_neg he,hp,vOpt,hv]
    by_cases h2 : entry M 2 i = 0
    · rw [if_pos h2]
      cases eu : upg M i with
      | none =>
        right
        refine ⟨by simp [High,h2,eu],?_⟩
        change sf (add (natT (entry M 1 p)) one) = _
        rw [T0H10Core.par1_row_eq_succ hs.r1s hp,nat_succ,idx,sf_ot (isOT_natT _)]
      | some j =>
        left
        refine ⟨.inr ⟨j,eu⟩,?_⟩
        have hh : High M j := .inl (by have := upg_target_e2 eu;have := hs.z2 j;omega)
        have hw := (ih j (hu h2 j eu) (upg_lt hi eu)).resolve_right (fun hh' => hh'.1 hh)
        simp only [hw.2]
        cases entry M 1 p <;> rfl
    · left
      refine ⟨.inl (by have := hs.z2 i;omega),?_⟩
      rw [if_neg h2,sumN_one_zeros ?_]
      · cases entry M 1 p <;> rfl
      intro t ht
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
      rw [bumpTerm,if_neg (h.no_bump hs.toSInv hj)]

theorem subscript_le (h : Safe A.1) (hc : Cons A.1 ρ) (hr : Rk A.1 rk)
    (hi : i < A.1.length) : ρ.v i ≤ wT := by
  obtain ⟨m,f,h⟩ := h
  obtain ⟨hs,hJ⟩ := sInvXJ_std A.2.1 A.2.2
  rcases subscript h hs hJ hc hr hi with hh|hh <;> rw [hh.2]
  exact (Deep.nat_lt _).le

end Ytosk.Inverse.Index.Strip
#print axioms Ytosk.Inverse.Index.Strip.subscript
#print axioms Ytosk.Inverse.Index.Strip.subscript_le
