import Inverse.VaultStridePath

/-! # Exact translation of every expansion from the second copy on -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Stride
open Normal (omega_psi omega_ot)

open Socket.Path (spine)

structure Route (M : Mat) (r L : Nat) (ρ : Valn) (k : Nat) : Prop extends Case M r L where
  path : Path (lower M) (r+L) ρ (k+2)
  root : spine (lower M) 0 = true
  mid : spine (lower M) r = true
  start : (valuation (expand M 2)).o (r+L) = fs (ρ.o (r+L)) (natT (k+2))
  step : ∀ n, transport M r (r+L) (fs (ρ.o r) (natT (k+n+2))) =
      fs (ρ.o (r+L)) (natT (k+n+3))
  good : Good (expand M 2)
  goal : ρ.o 0 = evaluate M
  ot : isOT (evaluate M) = true
  cf : cof (evaluate M) = .omega

namespace Route
variable (h : Route M r L ρ k)
include h

theorem equations (n : Nat) :
    Socket.Partial (lower M) (r+L) (valuation (expand M (n+2))) := by
  have hn : 2 ≤ n+2 := by omega
  rw [← h.first hn];exact (h.cut hn).partial_read

theorem iterate (n : Nat) : Good (expand M (n+2)) ∧
    (valuation (expand M (n+2))).o (r+L) = fs (ρ.o (r+L)) (natT (k+n+2)) := by
  induction n with
  | zero => exact ⟨h.good,h.start⟩
  | succ n ih =>
    obtain ⟨he,ht⟩ := h.copied (by omega : 2 ≤ n+2) ih.1
    rw [(h.path.along (h.equations n) (by omega) ih.2 (by have := h.pos;omega) h.mid).1,h.step] at he
    refine ⟨?_,he⟩
    have hn : 2 ≤ n+3 := by omega
    have hh (i) (hi : i < (expand M (n+3)).length) :
        ValidAt (expand M (n+3)) (valuation (expand M (n+3))) i := by
      rcases lt_or_ge i (r+L) with hl|hl
      · rw [Direct.cut_valid (h.cut hn) hl,h.first hn]
        exact h.path.front_valid (h.equations (n+1)) (by omega) he hl
      exact ht i hl hi
    exact ⟨fun i hi => (hh i hi).1,fun i hi => (hh i hi).2.1,fun i hi => (hh i hi).2.2⟩

theorem exact_fs (ha : Atomic M) (n : Nat) :
    evaluate (expand M (n+2)) = fs (evaluate M) (natT (k+n+2)) := by
  have hs := h.standard_step (n+2)
  rw [Weak.atomic_root (h.atomic ha (by omega)) hs.1 hs.2,← h.goal]
  exact (h.path.along (h.equations n) (by omega) (h.iterate n).2 (by have := h.pos;omega) h.root).1

theorem covers (ha : Atomic M) : Remaining.At M := by
  refine ⟨h.ot,fun n => ⟨n+2,le_rfl,?_⟩⟩
  rw [h.exact_fs ha]
  exact ⟨(Nested.increasing h.cf (by omega : n < k+n+2)).le,(omega_ot h.ot h.cf _).2⟩

#print axioms exact_fs
#print axioms covers
end Route

end Stride
end Ytosk.Inverse.ThirdRow
