import Inverse.VaultSlopeCap

/-! # No equality of fundamental sequence entries, even with independent indices -/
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

theorem first (d : Placed k L) (hs : standard (cap k L)) :
    evaluate (expand (cap k L) 1) = psi z (high L k 1) z := by
  have h := outline d.1 (consistent hs.1 hs.2) 1
  have ht := Std.exp 1 hs.1
  have hn := expand_ne_SRO hs.1 1
  have hc := consistent ht hn
  have hh := h.last d hc (j:=0) rfl
  rw [start_zero] at hh
  have ha := atom hc (h.atomic d.1 hc (by omega)) ht hn (by rw [hh];exact (large d).outer)
  exact (ha.value ht hn).trans hh

theorem no_match (d : Placed k L) (hs : standard (cap k L)) (i n : Nat) :
    evaluate (expand (cap k L) i) ≠ fs (evaluate (cap k L)) (natT n) := by
  rcases i with _|(_|j)
  · have h := (outline d.1 (consistent hs.1 hs.2) 0).len
    rw [show expand (cap k L) 0 = [] from List.length_eq_zero_iff.mp (h.trans (start_zero ..)),value d hs,sequence]
    exact (z_lt_psi _ _ _).ne
  · rw [first d hs,value d hs,sequence]
    exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt_app_of (by simp [Om])⟩)).ne
  obtain ⟨ha,hb⟩ := between d hs j
  have hc : cof (app (high L k 1) Lift.W) = .omega := by rw [cof_app _ (by decide)];rfl
  have ho : cof (evaluate (cap k L)) = .omega := by rw [value d hs];exact (omega_psi _ hc 0).1
  rcases Nat.lt_or_ge (j+1) n with hn|hn
  · exact (hb.trans_le ((Nested.increasing ho).monotone hn)).ne
  exact (((Nested.increasing ho).monotone hn).trans_lt ha).ne'

#print axioms no_match
end Ytosk.Inverse.Incline

