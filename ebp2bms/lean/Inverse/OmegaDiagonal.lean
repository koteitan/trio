import Inverse.OmegaDomain

/-! # The next fundamental sequence is a diagonal at a finite subscript -/
namespace Ytosk.Inverse.Index.OmegaTower
open T Forest Levels
open Mountain (Copies printCol)
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
variable {d r p n k i t : Nat} {M P Q : Mat} {ρ : Valn}

variable {m j : Nat}

theorem finite_lt (k : Nat) : natT k < wT :=
  (Strip.mono (Nat.lt_succ_self k)).trans (Deep.idx_lt _)

theorem big (i k : Nat) : cof (tower wT (Om (idx k)) i) = .big (natT k) := by
  induction i with
  | zero => exact big_idx k
  | succ i ih =>
    exact cof_psi_pass (valid i k).pos.ne' ih (finite_lt _)

theorem pass (i k : Nat) (x : T) :
    fs (tower wT (Om (idx k)) i) x = tower wT x i := by
  induction i with
  | zero => exact fs_idx k x
  | succ i ih =>
    rw [tower,fs_psi_pass (valid i k).pos.ne' (big i k) (finite_lt _),ih];rfl

def initial (n k : Nat) := psi (natT k) (peak n k) z
def gamma (n k j : Nat) := gamS (natT k) (peak (n+1) k) (initial n k) j
def stage (n k j : Nat) := tower wT (gamma n k j) (n+2)

theorem seed (n k : Nat) : SeedOK z (peak (n+1) k) (natT k) (initial n k) := by
  have hs : Ramp.Soft (peak n k) (peak (n+1) k) := by
    refine ⟨peak_lt (by omega) le_rfl,?_⟩
    intro u c _ _ g hg
    exact .inl (comps_lt (valid n k).ot _ (comps_mono (z_le _) hg)).le
  apply hs.seed (valid _ _).ot (big _ _) (z_le _) ((valid _ _).valid (isOT_natT _))
  rw [peak,peak,pass]
  have ht := tower_rise (s := wT) (psi_lt_psi.mpr (.inl (Deep.idx_lt k)) :
    Om (idx k) < psi wT one z) (n+1)
  rw [tower_move] at ht
  exact ht.le

theorem stage_eq (n k j : Nat) : fs (peak (n+1) k) (gamma n k j) = stage n k j := pass _ _ _

theorem gamma_next (n k j : Nat) :
    gamma n k (j+1) = psi (natT k) (stage n k j) z := by
  rw [gamma,gamS,← gamma,stage_eq]

theorem stage_ot (n k j : Nat) : isOT (psi z (stage n k j) z) = true := by
  rw [← stage_eq]
  exact isOT_diag_seed (valid (n+1) k).ot (big (n+2) k) (by simp [lt_z_false]) (seed n k) j

theorem stage_node (n k j r : Nat) : isOT (psi (natT r) (stage n k j) z) = true :=
  isOT_psi_iff.mpr ⟨isOT_natT _,isOT_arg (stage_ot n k j),rfl,z_le _,fun _ h =>
    comps_lt (stage_ot _ _ _) _ (comps_mono (z_le _) h)⟩

theorem stage_mass (n k j : Nat) : Mountain.Mass (stage n k j) := by
  have hg : Lift.W ≤ stage n k j := Mountain.upper_ge _
  refine ⟨isOT_arg (stage_ot _ _ _),hg,fun _ hq => ?_⟩
  rw [List.mem_singleton.mp hq];exact hg

theorem above_prev (n k j : Nat) (h : r < k) : peak (n+1) r < stage n k j := by
  apply tower_rise
  cases j with
  | zero =>
    change Om (idx r) < psi (natT k) (peak n k) z
    rcases (show r+1 ≤ k from h).eq_or_lt with e|e
    · rw [← e]
      exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,z_lt_psi _ _ _⟩)
    exact psi_lt_psi.mpr (.inl (Strip.mono e))
  | succ j =>
    rw [gamma_next]
    rcases (show r+1 ≤ k from h).eq_or_lt with e|e
    · rw [← e]
      exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,z_lt_psi _ _ _⟩)
    exact psi_lt_psi.mpr (.inl (Strip.mono e))

theorem stage_bounds (n k j : Nat) :
    fs (psi z (peak (n+1) k) z) (natT j) ≤ psi z (stage n k j) z ∧
    psi z (stage n k j) z < psi z (peak (n+1) k) z := by
  have hc : cof (peak (n+1) k) = .big (natT k) := big _ _
  have hn := (mass (n+1) k).ne
  have hμ : ¬ lt (natT k) z = true := by simp [lt_z_false]
  have hd : DiagAt z (peak (n+1) k) (natT k) (psi z (peak (n+1) k) z) := .here hn hc hμ
  have hl := hd.fs_le_fsD (Interval.gam_lower hc (initial n k) (le_refl j))
  rw [fsD_here hn hc] at hl
  rw [← stage_eq]
  exact ⟨hl,(lhd_diag_seed (valid _ _).ot hc hμ (seed n k) j).1⟩

#print axioms stage_bounds
end Ytosk.Inverse.Index.OmegaTower
