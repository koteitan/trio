import Inverse.OmegaHit

/-! # A bound on the value of an unfinished run of copies -/
namespace Ytosk.Inverse.Index.OmegaTower
open T Forest Levels
open Mountain (Copies printCol)
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
variable {d r p n k i t : Nat} {M P Q : Mat} {ρ : Valn}

open Normal (feed)
open Mountain (reset)
open Ramp (High)
variable {x y : T}

structure Partial (n r k : Nat) (x : T) : Prop where
  ot : isOT (psi z x z) = true
  high : x ≠ z → High (natT r) x
  lt : x < peak n (r+k)

namespace Partial
variable (h : Partial n (r+1) k x)
include h

theorem node : isOT (Levels.node r x) = true :=
  isOT_psi_iff.mpr ⟨isOT_natT _,isOT_arg h.ot,rfl,z_le _,fun _ hh =>
    comps_lt h.ot _ (comps_mono (z_le _) hh)⟩

theorem order : isOT (app (peak n r) (Levels.node r x)) = true :=
  isOT_app_of (peak_ot _ _) h.node (fun _ hq =>
    (Normal.small_node _ _).le.trans ((mass _ _).mem _ hq))

omit h in
theorem rise : peak n r < app (peak n r) (Levels.node r x) := by
  simpa [Levels.node] using (app_lt_app_left_iff (peak n r)).mpr (z_lt_psi (idx r) x z)

theorem extend (hl : x ≤ peak n r) :
    Partial n r (k+1) (app (peak n r) (Levels.node r x)) := by
  refine ⟨isOT_psi_iff.mpr ⟨rfl,h.order,rfl,z_le _,?_⟩,?_,?_⟩
  · intro q hq
    rw [comps_app] at hq
    apply lt_of_le_of_lt _ rise
    rcases List.mem_append.mp hq with hh|hh
    · exact (comps_lt (valid n r).ot _ hh).le
    rw [Levels.node,comps,if_neg (by simp [lt_z_false]),comps,List.append_nil] at hh
    rcases List.mem_cons.mp hh with rfl|hh
    · exact hl
    rcases List.mem_append.mp hh with hh|hh
    · exact (comps_lt h.ot _ hh).le.trans hl
    rw [comps_natT _ _ hh];exact z_le _
  · intro he
    refine ⟨he,fun q hq => ?_⟩
    rw [show succ (natT r) = idx r from (Normal.idx_succ _).symm]
    rw [summands_app] at hq
    rcases List.mem_append.mp hq with hh|hh
    · exact ((Normal.small_node r z).trans_le ((mass _ _).mem _ hh)).asymm
    have he : q = Levels.node r x := List.mem_singleton.mp hh
    rw [he]
    exact (show Om (idx r) ≤ Levels.node r x by
      rcases (z_le x).eq_or_lt with rfl|hp
      · exact le_rfl
      exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hp⟩)).le).not_gt
  exact Nested.app_lt (mono n (by omega : r < r+(k+1)))
    ((Normal.small_node _ _).trans_le (mass _ _).ge)

theorem merge :
    ∃ y, Partial n r (k+1) y ∧
      sf (psi (natT r) (app (peak n r) (Levels.node r x)) z) = psi (natT r) y z := by
  have hr : natT r < idx r := Strip.mono (Nat.lt_succ_self _)
  have he : spArg (natT r) z (peak n r) = peak n r := by
    have hh := sf_psi_spArg (isOT_natT r) (peak_ot n r)
    exact (psi.inj (hh.symm.trans (sf_ot ((valid n r).valid (isOT_natT _))))).2.1
  rw [sf_psi_spArg (isOT_natT _) h.order,spArg_app,he]
  change ∃ y, _ ∧ psi _ (feed _ _ _ _) _ = _
  rcases le_or_gt x (peak n r) with hh|hh
  · refine ⟨_,h.extend hh,?_⟩
    rw [feed,step_append h.node h.order (fun h => (hh.not_gt h).elim)];rfl
  refine ⟨x,⟨h.ot,?_,by rw [show r+(k+1) = r+1+k by omega];exact h.lt⟩,?_⟩
  · intro hn
    refine ⟨hn,fun q hq => ?_⟩
    have hq' := (h.high hn).2 _ hq
    have hu : Om (succ (natT r)) < Om (succ (natT (r+1))) := by
      rw [← Normal.idx_succ,← Normal.idx_succ]
      exact psi_lt_psi.mpr (.inl (Strip.mono (by omega : r+1 < r+1+1)))
    exact fun ht => hq' (ht.trans hu)
  rw [reset hr hh,Ramp.high_feed (h.high ((z_le _).trans_lt hh).ne') hr h.node]

end Partial
#print axioms Partial.merge
end Ytosk.Inverse.Index.OmegaTower
