import Inverse.NextDomain

/-! # The point immediately below a new input in the domain -/
namespace Ytosk.Inverse.Index.NextLayer
open T Forest Locate Relation
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open BMRank (rank value Correct)
variable {a b : exbOT.State} {D E : trio.State} {X : exbE0.State} {n i j : Nat}
open Extension (member member_dom next)
open Googology.Goals
variable {Y : exbE0.State} {m k : Nat}

open Extension (Domain zero omegaIndex)
open TrioStd TrioCofPsi
variable {α β : Term} {M : Mat}

theorem fs_strict (ha : AllNil α) (ho : α.OT) (hd : α.dom = Term.tw) :
    StrictMono (fun i => readTerm (α.fs (Term.numeral i))) := by
  induction α with
  | nil => contradiction
  | cons a b t _ ihb iht =>
    intro i j hij
    obtain ⟨rfl,hb,ht⟩ := ha
    cases t with
    | nil =>
      have hn : b ≠ .nil := by rintro rfl;contradiction
      rcases Term.dom_eq_one_or_tw _ (Term.OT_snd ho) (Term.lt_trans (small hb) te0_lt_tW) hn with h|h
      · exact LinkCell.fs_inc (α := .cons .nil b .nil) ⟨rfl,hb,ht⟩ h hij
      simp only [Term.fs_psi_of_tw h,readTerm]
      exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,ihb hb (Term.OT_snd ho) h hij⟩)
    | cons =>
      simp only [Term.fs,readTerm]
      exact psi_lt_psi.mpr (.inr (.inr ⟨rfl,rfl,iht ht (Term.OT_tail ho) hd hij⟩))

theorem strict (hn : X.1 ≠ .nil) (n : Nat) :
    StrictMono (fun i => readTerm (exbOT.step (member X (n+1)) i).1) := by
  rcases Term.dom_eq_one_or_tw _ X.2.1 (Term.lt_trans X.2.2 te0_lt_tW) hn with hd|hd
  · obtain ⟨Y,he,_⟩ := previous X hd
    obtain rfl : X = next Y := Subtype.ext he
    exact (SuccTower.steps_strict Y n).1
  intro i j hij
  simp only [Band.actual hd]
  exact midway_lt _ _ (fs_strict (allNil_of_state X) X.2.1 hd hij)

theorem interval (g : Graph b E) (hn : X.1 ≠ .nil)
    (hl : readTerm (member X n).1 < readTerm b.1)
    (hu : readTerm b.1 < readTerm (member X (n+1)).1) : exbOT.Rel b (member X (n+1)) := by
  cases g with
  | base h =>
    rcases h.range with h|⟨i,hi⟩
    · exact (hl.not_ge ((read_le _ _).mpr (Extension.prev_bound _ _ h ((read_lt _ _).mp hu)))).elim
    have hh : zero.1 < X.1 := by
      rw [← read_lt]
      exact lt_of_le_of_ne (z_le _) (by
        intro he
        exact hn (read_inj (show readTerm X.1 = readTerm Term.nil from he.symm)))
    exact ((hl.trans_le hi).not_gt ((read_lt _ _).mpr (Extension.term_cross zero X hh i n))).elim
  | @point Y m _ _ h =>
    rcases lt_trichotomy (readTerm (member Y (m+1)).1) (readTerm (member X (n+1)).1) with he|he|he
    · have hh := Extension.prev_bound X n (member_dom _ _) ((read_lt _ _).mp he)
      exact (hl.not_ge (h.below.1.le.trans ((read_le _ _).mpr hh))).elim
    · rw [← show member Y (m+1) = member X (n+1) from Subtype.ext (read_inj he)]
      exact h.rel
    exact (hu.not_gt (h.before (member_dom _ _) ((read_lt _ _).mp he)).1).elim

theorem Point.prev (h : Point X n a D) :
    ∃ b E, Graph b E ∧ readTerm b.1 < readTerm a.1 ∧
      ∀ c C, Graph c C → readTerm c.1 < readTerm a.1 → readTerm c.1 ≤ readTerm b.1 := by
  obtain ⟨hn,i,he⟩ := h.rel
  have hi := strict h.ne n
  cases i with
  | zero =>
    refine ⟨_,_,.old (member_dom X n),h.above.1,?_⟩
    intro c C g hl
    apply le_of_not_gt
    intro hu
    obtain ⟨_,j,rfl⟩ := interval g h.ne hu (hl.trans h.below.1)
    rw [he] at hl
    exact hl.not_ge (hi.monotone (Nat.zero_le j))
  | succ i =>
    obtain ⟨E,g⟩ := all_steps (member_dom X (n+1)) hn i
    have hb := hi (Nat.lt_succ_self i)
    refine ⟨_,_,g,by rw [he];exact hb,?_⟩
    intro c C hc hl
    by_cases hu : readTerm (member X n).1 < readTerm c.1
    · obtain ⟨_,j,rfl⟩ := interval hc h.ne hu (hl.trans h.below.1)
      rw [he] at hl
      exact hi.monotone (Nat.le_of_lt_succ (hi.lt_iff_lt.mp hl))
    have ha : readTerm (member X n).1 < readTerm (exbOT.step (member X (n+1)) i).1 := by
      rcases Term.dom_eq_one_or_tw _ X.2.1 (Term.lt_trans X.2.2 te0_lt_tW) h.ne with hd|hd
      · obtain ⟨Y,hy,_⟩ := previous X hd
        rw [show X = next Y from Subtype.ext hy]
        exact (Point.succ Y n i).above.1
      exact mid hd n i
    exact (le_of_not_gt hu).trans ha.le

#print axioms Point.prev
end Ytosk.Inverse.Index.NextLayer

