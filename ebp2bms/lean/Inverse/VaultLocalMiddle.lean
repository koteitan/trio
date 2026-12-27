import Inverse.VaultLocalAdjacent

/-! # An upper bound from one middle copy and the final subscript.
The fundamental-sequence calculation follows Ytosk.V3T0F.s1_core.
-/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Local
open V3Main.SeedPF (rpSucc)

theorem middle {a B v Y0 X' : T} {m : Nat}
    (hOld : isOT (psi a (spArg a B (psi v (app Y0 one) z)) z) = true)
    (hX : isOT (psi v (app Y0 one) z) = true) (hO : isOT (psi v Y0 z) = true)
    (hX' : Single X') (hm : 1 ≤ m)
    (hX'O : X' ≤ psi v Y0 z)
    (hy' : ∀ s' y', X' = psi s' y' z → s' ≠ v → y' = z) :
    psi a (spArg a (spArg a B (mulT (psi v Y0 z) m)) X') z <
      psi a (spArg a B (psi v (app Y0 one) z)) z := by
  obtain ⟨s',y',rfl⟩ := hX'.2
  set O := psi v Y0 z with hOdef
  set B' := spArg a B (mulT O m) with hB'
  have hnr := no_rw_after (a := a) (B := B) hO hm
  rw [← hOdef, ← hB'] at hnr
  have hMid : spArg a B (mulT O (m + 1)) = step a B' v Y0 z := by
    rw [mulT_succ', spArg_app, hOdef, spArg_single]
  have hnew : ¬ (lt B' y' = true ∧ lt (psi a z z) (psi s' y' z) = true) := by
    rintro ⟨h1,h2⟩
    by_cases hs : s' = v
    · subst s'
      have hyy : y' ≤ Y0 := by
        rw [hOdef] at hX'O
        exact le_of_not_gt fun h => hX'O.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h⟩))
      exact hnr ⟨lt_of_lt_of_le h1 hyy, lt_of_lt_of_le h2 hX'O⟩
    rw [hy' s' y' rfl hs] at h1
    exact T.not_lt_z _ h1
  have hArg : spArg a B (psi v (app Y0 one) z) ≠ z := by
    intro h
    have := lt_spArg a (b := B) hX (by simp)
    rw [h] at this; exact T.not_lt_z _ this
  have hlM : psi a (spArg a B (mulT O (m + 1))) z <
      psi a (spArg a B (psi v (app Y0 one) z)) z := by
    by_cases htr : lt B (app Y0 one) = true ∧ lt (psi a z z) (psi v (app Y0 one) z) = true
    · have hfsM : ∃ k, psi a (spArg a B (mulT O (m + 1))) z =
          fs (psi a (spArg a B (psi v (app Y0 one) z)) z) (natT k) := by
        by_cases hbad : lt B Y0 = true ∧ (split Y0 (psi (succ v) z z)).2 = z
        · refine ⟨m, ?_⟩
          have := t0_frame_swallow (n := m + 1) (by omega) hX hO htr hbad.1 hbad.2
          rw [show m + 1 - 1 = m by omega] at this
          exact this.symm
        exact ⟨m + 1, (t0_frame_trig (n := m + 1) (by omega) hOld hX hO htr hbad).symm⟩
      obtain ⟨k,hk⟩ := hfsM
      rw [hk]
      exact (lhd_fs hOld (validLt_natT hArg k)).1
    have hlt : O < psi v (app Y0 one) z := LB.psi_lt_succ_arg _ _
    have he : ∀ i, spArg a B (mulT O i) = add B (mulT O i) := by
      intro i
      induction i with
      | zero => simp [mulT,spArg]
      | succ i ih =>
        have hh : ¬ (lt (spArg a B (mulT O i)) Y0 = true ∧ lt (psi a z z) O = true) := by
          rcases Nat.eq_zero_or_pos i with rfl|hi
          · simp only [mulT,spArg]
            exact fun ⟨ha,hb⟩ => htr ⟨lt_trans ha (lt_app_one _),lt_trans hb hlt⟩
          exact no_rw_after hO hi
        rw [mulT_succ',spArg_app,hOdef,spArg_single,step,if_neg hh,ih,add_assoc',LB.add_mulT,
          ← mulT_succ']
    rw [he,spArg_single,step,if_neg htr]
    exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,add_lt_add_left B
      (mulT_lt (x:=O) (w:=psi v (app Y0 one) z) hlt ⟨_,_,rfl⟩ (by simp) _)⟩)
  rw [hMid] at hlM
  apply lt_of_le_of_lt _ hlM
  rw [spArg_single,step,if_neg hnew,step,if_neg hnr]
  exact psi_arg_le (add_le_add_left _ hX'O)

#print axioms middle

end Local
end Ytosk.Inverse.Horizontal
