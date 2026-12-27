import Inverse.VaultOrderBump

/-! # Bounds at the row-zero and row-two parents -/
namespace Ytosk.Inverse.OrderProof
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

variable (good : Regular)

open ThirdRow AT0
namespace Scene
variable (H : Scene M N r L q n)
include H

include good

theorem atParent (hne : q ≠ r) : (valuation N).v q ≤ (valuation M).v q := by
  have h := H.source
  have hg := good _ h.std
  obtain ⟨_,hr⟩ := rk_std h.std.1 h.std.2
  rw [H.dest,(Indirect.levels h H.parent hne hg H.reps
    (good _ (h.standard_step n))).2.1]
  exact (Thin.Proved.Ytosk.qn_vqlt h.std.1 h.std.2 (Thin.basic h.std hg hr) h.len h.par
    H.parent hne).le

theorem atRoot (ht : Twins M (valuation M)) (hk : n = k+3) :
    (valuation N).o r ≤ (valuation M).o r := by
  have h := H.source
  have hg := good _ h.std
  have hp := H.parent
  have hn (m : Nat) := good _ (h.standard_step (m+1))
  rw [H.dest,hk]
  by_cases hne : q = r
  · rw [hne] at hp
    simpa [ThirdRow.Local.Comparison] using (Gate.direct h hg hn hp k).2
  by_cases hc : Counted M r q
  · have hq := (Indirect.rows h hp hne).1
    have hq' : q ∈ CL M r := List.mem_filter.mpr ⟨hq,decide_eq_true hc⟩
    have ha := split_last_max _ _ (cl_sorted M r) hq' (fun _ hd =>
      Gate.last_child h hp hne _ (cl_mem_children hd))
    obtain ⟨_,hI,hC⟩ := h.setup hg hn
    have hw := Thin.Proved.Ytosk.qnUncRes_of_sibV h.std.1 h.std.2 hI h.len h.par hp hne ha
      (upgrade_order h.std hg (consistent h.std.1 h.std.2) ht)
    have hs := Thin.Proved.Ytosk.qn_sigmaB h.std.1 h.std.2 hI h.len h.par hp hne ha hw
    exact (Middle.bounds h hp hne ha hI hC hs hn (k+1)).2.le
  obtain ⟨d,hd⟩ := Indirect.front h hp hne hc
  exact (Indirect.seed_bounds h hp hne good hc (Indirect.from_matching h hp hne good ht hc hd)
    (k+1)).2.le

#print axioms atRoot
end Scene

end Ytosk.Inverse.OrderProof

