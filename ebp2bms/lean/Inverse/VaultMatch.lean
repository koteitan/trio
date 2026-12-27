import Inverse.VaultRise

/-! # Exact index correspondence for all occurrences of the two-level diagonal -/
namespace Ytosk.Inverse.Vault.Replay
open T Forest Graft Levels
open Principal (standard)
open Markers (A)
open Stack (Tree Roots)
variable {P M N : Mat} {k i : Nat} {x y b : T}

open BMRank (rank Correct)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
variable {D E : trio.State} {a : exbOT.State}
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

open Inlay.Sub (initial)
open Pocket (Solid stable_zero)
open Pocket.Panel (Stable)
open Pocket.Double (part more stage series val_lim expansion step)
open Entry (around)
variable {S U : Nat → Mat} {u v : T}

theorem at_row (h : Row S u) (ha : Atomic P) (hp : standard P) (he : Snoc.arg P = b)
    (hs : standard (P ++ panel 1 (S 1))) (ho : isOT (initial.val b u) = true) :
    evaluate (P ++ panel 1 (S 1)) = initial.val b u := by
  have hr := (Row.panel_pre (h.pre 1)).read (March.empty 1)
    (by rw [app_z_right];exact isOT_app_right (isOT_arg ho))
  rw [List.append_nil,app_z_right] at hr
  exact read hr.simple ha hp he (by simp [panel,fixed,shell,Normal.block]) hs ho

namespace Series
variable (h : Stable S u) (g : Solid U v) (hv : v < Lift.W)
  (ha : Atomic P) (hp : standard P) (he : Snoc.arg P = b)
  (hs : standard (P ++ part S (more U) 1))
  (ho : isOT (initial.val b (Pocket.Double.top u v)) = true)
include h g hv ha hp he hs ho

theorem at_succ (n : Nat) :
    evaluate (expand (P ++ part S (more U) 1) (n+1)) =
    fs (initial.val b (Pocket.Double.top u v)) (natT n) := by
  have hst : standard (expand (P ++ part S (more U) 1) (n+1)) :=
    ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
  rw [expansion h g,Pocket.Double.step h g] at hst ⊢
  have hot := (Normal.omega_ot ho (val_lim b u v n).1 n).1
  rw [(val_lim b u v _).2] at hot ⊢
  exact at_row (Pocket.Double.stable h g hv n).row ha hp he hst hot

theorem exact_indices (hb : isOT (psi z b z) = true) (i n : Nat) :
    evaluate (expand (P ++ part S (more U) 1) i) =
      fs (initial.val b (Pocket.Double.top u v)) (natT n) ↔ i = n+1 := by
  cases i with
  | zero =>
    have he' : evaluate P = psi z b z := by
      rw [Weak.eval_atomic ha hp.1 hp.2,he,← sp_eq_spArg,sp_fold b z hb];rfl
    rw [expansion h g,show copies (part S U 1) 2 0 = [] from rfl,List.append_nil,he',
      (val_lim b u v n).2]
    have hl : psi z b z < initial.val b (around u v (series u v n)) :=
      psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt_app_of (by simp [Low.part])⟩)
    exact iff_of_false hl.ne (by omega)
  | succ i =>
    rw [at_succ h g hv ha hp he hs ho,Nat.succ.injEq]
    exact (Nested.increasing (val_lim b u v 0).1).injective.eq_iff

theorem bounds : Remaining.At (P ++ part S (more U) 1) := by
  rw [Remaining.At]
  have ht := at_row (Pocket.Double.row h g hv) ha hp he hs ho
  change evaluate (P ++ part S (more U) 1) = _ at ht
  rw [ht]
  refine ⟨ho,fun n => ⟨n+2,le_rfl,?_⟩⟩
  rw [at_succ h g hv ha hp he hs ho (n+1)]
  exact ⟨(Nested.increasing (val_lim b u v 0).1 (Nat.lt_succ_self n)).le,
    (Normal.omega_ot ho (val_lim b u v 0).1 _).2⟩

end Series
namespace Rise

theorem exact_all (k i n : Nat) :
    evaluate (expand (edge.endpoint k).1 i) = fs (edge.term k) (natT n) ↔ i = n+1 :=
  Series.exact_indices stable_zero Solid.empty (by decide) (Forest.base _) (A k).2
    (Gaps.first_arg k) (standard_at k) (edge.valid k) (Markers.top_ot k) i n

theorem bounds (k : Nat) : Remaining.At (edge.endpoint k).1 :=
  Series.bounds stable_zero Solid.empty (by decide) (Forest.base _) (A k).2
    (Gaps.first_arg k) (standard_at k) (edge.valid k)

theorem exact_start (i n : Nat) :
    evaluate (expand roof.1 i) = fs ceiling (natT n) ↔ i = n+1 := by
  have he : roof.1 = Canopy.roof.1 ++ tailM := by
    change Canopy.roof.1 ++ Inlay.fixed ++ columns 1 = _
    rw [List.append_assoc];rfl
  have hs : standard (Canopy.roof.1 ++ tailM) := he ▸ roof.2
  rw [he]
  exact Series.exact_indices stable_zero Solid.empty (by decide) Canopy.large.seed.atomic
    Canopy.roof.2 Canopy.large.eq hs edge.ot Canopy.ceiling_ot i n

#print axioms bounds
#print axioms exact_all
#print axioms exact_start
end Rise
end Ytosk.Inverse.Vault.Replay
