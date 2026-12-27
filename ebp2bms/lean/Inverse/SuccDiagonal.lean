import Inverse.IndexChecked
import Inverse.OmegaRank

/-! # The diagonal for towers at an arbitrary successor index -/
namespace Ytosk.Inverse.Index.SuccTower
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open Extension (next member)
variable {M P N Q : Mat} {ρ : Valn} {a b s x y : T} {n m d p r i j k t : Nat}
variable (X : exbE0.State)


def height (a : T) (n : Nat) := tower (succ a) z (n+1)

theorem at_next : readTerm (next X).1 = succ (readTerm X.1) :=
  Locate.Fan.read_add _ _

theorem member_value (n : Nat) :
    readTerm (member (next X) n).1 = psi z (height (readTerm X.1) n) z := by
  rw [member,step_value _ _ rfl,at_next];rfl

def gamma (a : T) (n j : Nat) := gamS a (height a (n+1)) (psi a (height a n) z) j
def blockArg (a : T) (n j : Nat) := tower (succ a) (gamma a n j) (n+1)

theorem big (a : T) (n : Nat) : cof (height a n) = .big a := by
  induction n with
  | zero =>
    have hn : succ a ≠ z := (lt_of_le_of_lt (z_le _) (lt_succ_self a)).ne'
    change cof (Om (succ a)) = _
    simp [Om,cof,hn,isSucc_succ,init_succ]
  | succ n ih =>
    exact cof_psi_pass (z_lt_psi _ _ _).ne' ih (lt_succ_self _)

theorem pass (a x : T) (n : Nat) : fs (height a n) x = tower (succ a) x n := by
  induction n with
  | zero =>
    have hn : succ a ≠ z := (lt_of_le_of_lt (z_le _) (lt_succ_self a)).ne'
    change fs (Om (succ a)) x = x
    simp [Om,fs,hn,isSucc_succ]
  | succ n ih =>
    change fs (psi (succ a) (height a n) z) x = _
    have hn : height a n ≠ z := (z_lt_psi _ _ _).ne'
    rw [fs_psi_pass hn (big a n) (lt_succ_self _),ih];rfl

theorem gamma_next (a : T) (n j : Nat) :
    gamma a n (j+1) = psi a (blockArg a n j) z := by
  rw [gamma,gamS,pass];rfl

theorem value_ot (n : Nat) : isOT (psi z (height (readTerm X.1) n) z) = true := by
  rw [← member_value];exact (read_ot _).mpr (member _ _).2.1

theorem seed (n : Nat) : SeedOK z (height (readTerm X.1) (n+1)) (readTerm X.1)
    (psi (readTerm X.1) (height (readTerm X.1) n) z) := by
  have hs : Ramp.Soft (height (readTerm X.1) n) (height (readTerm X.1) (n+1)) := by
    refine ⟨tower_lt _ _,?_⟩
    exact fun _ _ _ _ _ hg => .inl (comps_lt (value_ot X n) _ (comps_mono (z_le _) hg)).le
  have ho := value_ot X n
  have he : isOT (psi (readTerm X.1) (height (readTerm X.1) n) z) = true :=
    isOT_psi_iff.mpr ⟨(read_ot _).mpr X.2.1,isOT_arg ho,rfl,z_le _,fun _ h =>
      comps_lt ho _ (comps_mono (z_le _) h)⟩
  apply hs.seed (value_ot X _) (big _ _) (z_le _) he
  rw [pass]
  exact (tower_rise (z_lt_psi _ _ _) _).le


theorem block_ot (n j : Nat) :
    isOT (psi z (blockArg (readTerm X.1) n j) z) = true := by
  rw [blockArg,← pass]
  exact isOT_diag_seed (value_ot X _) (big _ _) (by simp [lt_z_false]) (seed X n) j

theorem bounds (n j : Nat) :
    fs (psi z (height (readTerm X.1) (n+1)) z) (natT j) ≤ psi z (blockArg (readTerm X.1) n j) z ∧
    psi z (blockArg (readTerm X.1) n j) z < psi z (height (readTerm X.1) (n+1)) z := by
  let a := readTerm X.1
  have hn : height a (n+1) ≠ z := (z_lt_psi _ _ _).ne'
  have hc := big a (n+1)
  have hμ : ¬ lt a z = true := by simp [lt_z_false]
  have hd : DiagAt z (height a (n+1)) a (psi z (height a (n+1)) z) := .here hn hc hμ
  have hl := hd.fs_le_fsD (Interval.gam_lower hc (psi a (height a n) z) (le_refl j))
  rw [fsD_here hn hc] at hl
  rw [blockArg,← pass]
  exact ⟨hl,(lhd_diag_seed (value_ot X _) hc hμ (seed X n) j).1⟩

#print axioms bounds
end Ytosk.Inverse.Index.SuccTower
