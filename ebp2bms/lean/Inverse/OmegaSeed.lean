import Inverse.OmegaWindow

/-! # Starting a diagonal at any value of the incomplete last block -/
namespace Ytosk.Inverse.Index.OmegaTower
open T Forest Levels
open Mountain (Copies printCol)
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
variable {d r p n k i t : Nat} {M P Q : Mat} {ρ : Valn}
variable {m j q l : Nat} {x : T}
open Groups (liftBy lift_shift)

variable {y : T}
def climbArg (n r : Nat) (x : T) : Nat → T
  | 0 => x
  | j+1 => tower wT (psi (natT r) (climbArg n r x j) z) (n+2)

theorem climb_gamma (n r : Nat) (x : T) (j : Nat) :
    psi (natT r) (climbArg n r x j) z =
      gamS (natT r) (peak (n+1) r) (psi (natT r) x z) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [climbArg,ih,gamS,peak,pass]

theorem climb_stage (n r j : Nat) : climbArg n r (peak n r) (j+1) = stage n r j := by
  rw [climbArg,climb_gamma];rfl

theorem climb_mono (n r j : Nat) : StrictMono (fun x => climbArg n r x j) := by
  intro a b h
  induction j with
  | zero => exact h
  | succ j ih => exact tower_rise (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,ih⟩)) _

theorem climb_limit (n r : Nat) : StrictMono (climbArg n r (peak n r)) := by
  apply strictMono_nat_of_lt_succ
  intro j
  induction j with
  | zero =>
    have hh := tower_rise (s := wT) (psi_lt_psi.mpr (.inl (Deep.idx_lt r)) :
      Om (idx r) < psi wT (initial n r) z) (n+1)
    rw [tower_move] at hh;exact hh
  | succ j ih => exact tower_rise (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,ih⟩)) _

structure Lower (n r : Nat) (x : T) : Prop where
  ot : isOT (psi z x z) = true
  high : x ≠ z → Ramp.High (natT r) x
  le : x ≤ peak n r

namespace Lower
variable (h : Lower n r x)
include h

theorem seed_at : SeedOK z (peak (n+1) r) (natT r) (psi (natT r) x z) := by
  have hs : Ramp.Soft x (peak (n+1) r) := by
    refine ⟨h.le.trans_lt (peak_lt (by omega) le_rfl),?_⟩
    intro u c _ _ g hg
    exact .inl (comps_lt h.ot _ (comps_mono (z_le _) hg)).le
  have hx : isOT (psi (natT r) x z) = true :=
    isOT_psi_iff.mpr ⟨isOT_natT _,isOT_arg h.ot,rfl,z_le _,fun _ hh =>
      comps_lt h.ot _ (comps_mono (z_le _) hh)⟩
  apply hs.seed (valid _ _).ot (big _ _) (z_le _) hx
  rw [peak,pass]
  have ht := tower_rise (s := wT) (psi_lt_psi.mpr (.inl (Deep.idx_lt r)) :
    Om (idx r) < psi wT one z) (n+1)
  rw [tower_move] at ht
  exact h.le.trans ht.le

theorem node_ot (j : Nat) : isOT (psi (natT r) (climbArg n r x j) z) = true := by
  rw [climb_gamma]
  exact gamS_ot (valid (n+1) r).ot (big (n+2) r) (by simp [lt_z_false]) h.seed_at j

theorem partialAt (j : Nat) : Partial (n+1) r 0 (climbArg n r x j) := by
  cases j with
  | zero => exact ⟨h.ot,h.high,h.le.trans_lt (peak_lt (by omega) le_rfl)⟩
  | succ j =>
    have ht := (climb_mono n r (j+1)).monotone h.le
    change climbArg n r x (j+1) ≤ climbArg n r (peak n r) (j+1) at ht
    rw [climb_stage] at ht
    have hl : stage n r j < peak (n+1) r :=
      (psi_lt_psi_z_iff.mp (stage_bounds n r j).2).resolve_left (lt_irrefl _)
        |>.2
    refine ⟨?_,?_,ht.trans_lt hl⟩
    · rw [climbArg,climb_gamma]
      have ho := isOT_diag_seed (valid (n+1) r).ot (big (n+2) r) (by simp [lt_z_false]) h.seed_at j
      change isOT (psi z (fs (tower wT (Om (idx r)) (n+2)) _) z) = true at ho
      rw [pass] at ho
      exact ho
    intro hn
    refine ⟨hn,fun q hq => ?_⟩
    rw [← Normal.idx_succ,List.mem_singleton.mp hq]
    exact ((Normal.small_node r z).trans_le (Mountain.upper_ge _)).asymm

theorem upper (hj : j ≤ k) :
    climbArg n r x j ≤ climbArg n r (peak n r) k :=
  ((climb_mono n r j).monotone h.le).trans ((climb_limit n r).monotone hj)

end Lower

theorem lower_full (n r : Nat) : Lower n r (peak n r) := by
  refine ⟨(valid _ _).ot,fun h => ⟨h,fun _ hh => ?_⟩,le_rfl⟩
  rw [← Normal.idx_succ]
  exact ((Normal.small_node r z).trans_le ((mass _ _).mem _ hh)).asymm

#print axioms Lower.partialAt
end Ytosk.Inverse.Index.OmegaTower
