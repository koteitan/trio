import Inverse.OmegaClosed

/-! # Prefix inversion on the extended domain up to and including A(omega+1) -/
namespace Ytosk.Inverse.Index.Extension
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
variable {M N P : Mat} {j i n d : Nat} {a b c : exbOT.State} {α β γ : Term}
open Googology.Goals Relation
open TrioCofPsi (psiOmega)
variable (X : exbE0.State)
open TrioSucc (auState sX sR sI sZ ladder towerT towerMatrix)
open Witness (low lowM num)
variable (Y : exbE0.State)


open Locate
variable {D : trio.State}

theorem original_hit : Hit (trioSource X) (output _ (source X)) := by
  by_cases hz : X.1 = .nil
  · obtain rfl : X = zero := Subtype.ext hz
    exact (below _ (by rw [member_eq];decide : (trioSource zero).1 ≤ (member omegaIndex 1).1)).2
  rw [show output _ (source X) = state X from Subtype.ext (agrees X hz)]
  exact Index.hit X hz

theorem omega_member (n : Nat) : Hit (member omegaIndex n) (output _ (member_dom omegaIndex n)) := by
  cases n with
  | zero =>
    rw [out_zero,member_zero]
    exact original_hit _
  | succ n =>
    rw [OmegaTower.image]
    exact OmegaTower.hit n

theorem omega_successor :
    Locate.Closed (trioSource (next omegaIndex)) (output _ (source (next omegaIndex))) := by
  rw [show output _ (source (next omegaIndex)) = state (next omegaIndex) from
    Subtype.ext (agrees _ (by decide))]
  constructor
  · rintro _ ⟨_,k,rfl⟩;exact ⟨_,omega_member k⟩
  rintro _ ⟨_,k,rfl⟩
  exact step_hit _ (by decide) _

theorem closed_below (ha : Domain a) (hl : a.1 ≤ (member omegaIndex 1).1) :
    Locate.Closed a (output _ ha) := by
  have hb : readTerm a.1 ≤ Fan.ceiling := ((read_le _ _).mpr hl).trans
    (by rw [member_eq];decide : readTerm (member omegaIndex 1).1 ≤ Fan.ceiling)
  have hi : Fan.segment.Inside (output _ ha) := by
    let b : Fan.segment.terms.State := ⟨a,(Fan.domain a).mpr hb⟩
    have h := (below ha hl).2.unique (Locate.Fan.endpoint.hit b)
    rw [h];exact Subtype.property _
  constructor
  · intro b hr
    exact Locate.Fan.total_below (((source_reach _ _).mp (.single hr)).le.trans hb)
  intro D hr
  exact roundTrip_iff.mp (Locate.Fan.endpoint.down ((ReflTransGen.single hr).trans hi))

theorem omega_segment (ha : Domain a) (hl : a.1 ≤ (trioSource (next omegaIndex)).1) :
    Hit a (output _ ha) ∧ Locate.Closed a (output _ ha) := by
  rcases Term.le_iff_lt_or_eq.mp hl with hl|he
  case inr =>
    obtain rfl : a = trioSource (next omegaIndex) := Subtype.ext he
    exact ⟨original_hit _,omega_successor⟩
  have small (hh : a.1 < (member omegaIndex 1).1) : Hit a (output _ ha) ∧ Locate.Closed a (output _ ha) :=
    let h := Term.le_iff_lt_or_eq.mpr (.inl hh)
    ⟨(below _ h).2,closed_below _ h⟩
  have hh := ha
  rcases hh with ⟨n,rfl⟩|⟨X,n,rfl⟩
  · exact small (num_member _ _ _)
  rcases Term.lt_trichotomy X.1 Term.tw with hx|hx|hx
  · exact small (term_cross _ _ hx n 1)
  · obtain rfl : X = omegaIndex := Subtype.ext hx
    cases n with
    | zero => exact ⟨omega_member 0,closed_below _ (by rw [member_eq,member_eq];decide)⟩
    | succ n =>
      refine ⟨omega_member _,?_⟩
      rw [OmegaTower.image]
      exact OmegaTower.closed _
  rw [member_eq] at hl
  have hu : (next omegaIndex).1 ≤ X.1 := by
    rcases Term.lt_trichotomy X.1 (next omegaIndex).1 with h|h|h
    · exact Term.le_iff_lt_or_eq.mpr (.inr (eq_addT_t1_of_between hx (Term.le_iff_lt_or_eq.mpr (.inl h))).symm)
    · exact Term.le_iff_lt_or_eq.mpr (.inr h.symm)
    exact Term.le_iff_lt_or_eq.mpr (.inl h)
  rw [towerT] at hl
  rcases Term.psi_lt_psi_iff.mp hl with h|⟨_,h⟩
  · exact (Term.lt_irrefl _ h).elim
  rcases Term.psi_lt_psi_iff.mp h with h|⟨_,h⟩
  · rcases Term.le_iff_lt_or_eq.mp hu with h'|h'
    · exact (Term.lt_irrefl _ (Term.lt_trans h h')).elim
    exact (Term.lt_irrefl _ (h' ▸ h : X.1 < X.1)).elim
  exact (Term.not_lt_nil _ h).elim

#print axioms omega_segment
end Ytosk.Inverse.Index.Extension
