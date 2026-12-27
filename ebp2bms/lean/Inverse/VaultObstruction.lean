import Inverse.VaultSweepExact

/-! # Three possible obstructions expressed using the fixed recurrence alone -/
namespace Ytosk.Inverse.Vault.Sweep
open T Forest Locate
open Principal (standard)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Replay
open BMRank (Correct rank)
variable {c : Cursor} {M : Mat} {i k n f : Nat} {P : Mat → Bool} {D : trio.State}

open Recurrence (Limit)
open Replay.Peak

def Defect (M : Mat) : Prop :=
  isOT (evaluate M) = false ∨
  (∃ i, evaluate M ≤ Recurrence.sequence M i) ∨
  (∃ x, isOT x = true ∧ x < evaluate M ∧ ∀ i, Recurrence.sequence M i < x)

theorem defect_iff {M : Mat} (hi : StrictMono (Recurrence.sequence M)) :
    Defect M ↔ ¬ Limit (Recurrence.sequence M) (evaluate M) := by
  constructor
  · rintro (h|⟨i,h⟩|⟨x,hx,hl,h⟩) hu
    · exact Bool.false_ne_true (h.symm.trans hu.1)
    · exact lt_irrefl _ ((hu.2 _ hu.1).mpr ⟨i+1,h.trans_lt (hi (Nat.lt_succ_self i))⟩)
    obtain ⟨i,h'⟩ := (hu.2 x hx).mp hl
    exact (h i).not_gt h'
  intro hn
  by_cases ho : isOT (evaluate M) = true
  · by_cases he : ∃ i, evaluate M ≤ Recurrence.sequence M i
    · exact .inr (.inl he)
    right;right
    by_contra h
    refine hn ⟨ho,fun x hx => ⟨fun hl => ?_,?_⟩⟩
    · by_contra he'
      apply h
      exact ⟨x,hx,hl,fun i => (hi (Nat.lt_succ_self i)).trans_le
        (le_of_not_gt (fun hh => he' ⟨i+1,hh⟩))⟩
    rintro ⟨i,hi'⟩
    exact hi'.trans (lt_of_not_ge fun hh => he ⟨i,hh⟩)
  left;exact Bool.eq_false_iff.mpr ho

structure Obstruction (D : trio.State) : Prop where
  large : Fixed.Large D.1
  earlier : Earlier D
  listed : ∀ n, D.1.length ≤ n → D.1 ∈ remain n
  regular : ∀ n, isOT (Recurrence.sequence D.1 n) = true
  increasing : StrictMono (Recurrence.sequence D.1)
  defect : Defect D.1

theorem obstruction_iff : (¬ Complete) ↔ ∃ D, Obstruction D := by
  constructor
  · intro hf
    by_contra hn
    apply hf
    apply Peak.complete_by
    intro k D hd hc ih
    by_contra he
    have h := hc.regular.toLarge
    obtain ⟨hi,hv⟩ := Recurrence.series h ih
    exact hn ⟨D,h,ih,fun _ => retained hc hd ih he,hv,hi,
      (defect_iff hi).mpr (mt (Recurrence.limit_iff h ih).mpr he)⟩
  rintro ⟨D,h⟩ hc
  exact (defect_iff h.increasing).mp h.defect
    ((Recurrence.limit_iff h.large h.earlier).mp (BMRank.complete_iff.mp hc D))

theorem complete_iff_no_defect :
    Complete ↔ ∀ n, ∀ M ∈ remain n, Fixed.Large M → ¬ Defect M := by
  constructor
  · intro hc n M hm hl
    let D : trio.State := ⟨M,(eligible_of_mem hm).1⟩
    have he := Replay.earlier hc D
    exact fun h => (defect_iff (Recurrence.series hl he).1).mp h
      ((Recurrence.limit_iff hl he).mp (BMRank.complete_iff.mp hc D))
  intro h
  by_contra hn
  obtain ⟨D,hD⟩ := obstruction_iff.mp hn
  exact h _ _ (hD.listed _ le_rfl) hD.large hD.defect

#print axioms obstruction_iff
#print axioms complete_iff_no_defect
end Ytosk.Inverse.Vault.Sweep
