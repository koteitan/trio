import Inverse.VaultSlopeRead

/-! # Normalization and strict bounds for a repeated large argument -/
namespace Ytosk.Inverse.Incline
open T Relation Groups Forest
open Third (offset span)
open Layers (start unit start_succ increasing start_zero)
open Principal (standard)
variable {M N : Mat} {k m j q i p t a r : Nat} {L : List (Mat × T)} {ρ : Valn}
open Markers
open Layers (high high_gt high_ot high_fixed)

open Levels (idx)
open Normal (small_node omega_psi)
variable {x y b : T}

def shelf (b : T) (m : Nat) := app b (Levels.node m b)
def ceiling (b : T) := psi z (app b Lift.W) z
def stage (b : T) (m : Nat) := psi z (shelf b m) z

structure Large (b : T) : Prop where
  mass : Mountain.Mass b
  outer : isOT (psi z b z) = true

theorem large (d : Placed k L) : Large (high L k 1) := by
  have he : wT ≤ tw (Layers.base L 1) k := by
    cases k with
    | zero =>
      rw [tw,at_one]
      rcases (one_le_of_ne_z d.arg_small.2.ne').eq_or_lt with h|h
      · unfold unit;rw [← h];exact le_rfl
      exact (omega_lt_omega isOT_one d.arg_small.1.ot h).le
    | succ k => exact (by decide : wT < Om one).le.trans (high_gt d k 0).le
  have hh : Lift.W ≤ high L k 1 := by
    rcases he.eq_or_lt with h|h
    · unfold high;rw [tw,← h];exact le_rfl
    exact (psi_lt_psi_z_iff.mpr (.inl h)).le
  exact ⟨⟨high_ot d _ _,hh,fun q h => by rw [List.mem_singleton.mp h];exact hh⟩,Layers.out_ot d 1 0⟩

namespace Large
variable (h : Large b)
include h

theorem node (i : Nat) : isOT (psi (natT i) b z) = true :=
  isOT_psi_iff.mpr ⟨isOT_natT i,h.mass.ot,rfl,z_le _,fun q hq =>
    comps_lt h.outer q (comps_mono (z_le _) hq)⟩

theorem plus {x : T} (hot : isOT x = true) (hb : head x ≤ Lift.W)
    (hc : ∀ q ∈ comps z x, q ≤ b) (hn : x ≠ z) (i : Nat) :
    isOT (psi (natT i) (app b x) z) = true := by
  refine isOT_psi_iff.mpr ⟨isOT_natT i,isOT_app_of h.mass.ot hot
    (fun q hq => hb.trans (h.mass.mem _ hq)),rfl,z_le _,?_⟩
  intro q hq
  rw [comps_app] at hq
  apply lt_of_le_of_lt _ (lt_app_of hn)
  rcases List.mem_append.mp hq with hh|hh
  · exact (comps_lt (h.node i) _ hh).le
  exact hc _ (comps_mono (z_le _) hh)

theorem valid : isOT (ceiling b) = true := by
  apply h.plus (x:=Lift.W) (by decide) le_rfl _ (by decide) 0
  intro q hq
  exact (show ∀ q ∈ comps z Lift.W, q ≤ Lift.W by decide) _ hq |>.trans h.mass.ge

theorem shelf_ot (i m : Nat) : isOT (psi (natT i) (shelf b m) z) = true := by
  apply h.plus (x:=Levels.node m b) (h.node (m+1)) (small_node _ _).le _ (by simp [Levels.node]) i
  intro q hq
  rw [Levels.node,comps] at hq
  simp only [List.mem_append,comps,List.not_mem_nil,or_false] at hq
  split at hq
  · contradiction
  simp only [List.mem_cons,List.mem_append] at hq
  rcases hq with rfl|hh|hh
  · exact le_rfl
  · exact (comps_lt h.outer _ hh).le
  rw [comps_natT _ _ hh];exact z_le _

theorem shelf_cut (hr : r < m) : cut (idx (r+1)) (shelf b m) = shelf b m := by
  have hh : AllGe (idx (r+1)) (shelf b m) := by
    apply allGe_of_summands
    intro q hq
    rw [shelf,summands_app] at hq
    rcases List.mem_append.mp hq with hq|hq
    · exact (lt_of_lt_of_le (small_node (r+1) z) (h.mass.mem _ hq)).asymm
    rw [List.mem_singleton.mp hq]
    exact fun hg => (Strip.mono.monotone (show r+1+1 ≤ m+1 by omega)).not_gt (psi_lt_om_iff.mp hg)
  simpa using cut_app (d:=z) (by trivial) hh

theorem erase (hr : r < m) :
    sf (psi (natT r) (add b (Levels.node r (shelf b m))) z) = psi (natT r) (shelf b m) z := by
  have ho : isOT (app b (Levels.node r (shelf b m))) = true := isOT_app_of h.mass.ot (h.shelf_ot (r+1) m)
    (fun q hq => (small_node r _).le.trans (h.mass.mem _ hq))
  have ht : b < shelf b m := lt_app_of (by simp [Levels.node])
  have he : psi (natT r) z z < Levels.node r (shelf b m) :=
    psi_lt_psi_z_iff.mpr (.inl (Strip.mono (Nat.lt_succ_self _)))
  rw [add_eq_app ho,sf,sf_ot (isOT_natT _),sf_ot ho,sf,add_z_right,sp_eq_spArg,
    spArg_app]
  have hf := sp_fold b z (h.node r)
  rw [sp_eq_spArg] at hf
  rw [(psi.inj hf).2.1,← sp_eq_spArg]
  rw [Levels.node,sp,if_pos ⟨ht,he⟩]
  simp only [show add (idx r) one = idx (r+1) from Levels.nat_succ _,h.shelf_cut hr,sub]
  rw [if_neg (show ¬ lt (psi (idx r) (shelf b m) z) (psi (idx r) (shelf b m) z) = true from lt_irrefl' _),add_z_right];rfl

end Large
#print axioms Large.erase
#print axioms Large.shelf_ot
end Ytosk.Inverse.Incline

