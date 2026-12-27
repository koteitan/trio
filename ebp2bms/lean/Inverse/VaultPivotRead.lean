import Inverse.VaultPivotSplice

/-! # Scalar recurrence for arbitrary row-one expansions, including interior parents -/
namespace Ytosk.Inverse.Pivot
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

def read (M : Mat) (i : Nat) (x : T) :=
  (Socket.run M (M.length-1) x (2*M.length)).o i

def seed (M : Mat) (r : Nat) := (valuation (expand M 2)).o r

namespace Case
variable (h : Case M r L d)
include h

theorem forced (hs : Socket.Partial M (r+L) σ) (hi : i < r+L) :
    σ.o i = read M i (σ.o (r+L)) := by
  obtain ⟨u,hu⟩ := rk_std h.std.1 h.std.2
  obtain ⟨q,hq,hl⟩ := compress_rank hu
  have ht := h.len
  rw [read,show M.length-1 = r+L by omega]
  exact ((Socket.determines ht.symm h.zero hs hq hi _).1 (hl i (by omega) true)).symm

theorem copy (i n : Nat) (hi : i < r+L) :
    (valuation (expand M (n+3))).o i =
      read M i ((valuation (expand M (n+2))).o r) := by
  rw [h.step,h.step,h.forced (h.before (by omega : 2 ≤ n+3)) hi,
    h.splice (by omega : 2 ≤ n+3) (h.before (by omega : 2 ≤ n+2)) (fun _ _ _ _ _ => rfl)]
  rfl

theorem pivot (n : Nat) : (valuation (expand M (n+2))).o r = (read M r)^[n] (seed M r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [h.copy r n (by have := h.pos;omega),ih,Function.iterate_succ_apply']

theorem atomic (ha : Atomic M) (hn : 0 < n) : Atomic (expand M n) := by
  rw [h.step]
  have ht := h.pos
  have hd : d ≠ 0 := by
    have := anc0_e0_lt h.anc (by omega)
    rw [h.delta] at this;omega
  exact ⟨List.length_pos_iff.mp (by rw [TRIO.gexp_length h.len];have := Nat.mul_pos hn ht;omega),
    fun _ hi hl => positive ha h.len (.inr hd) hi hl⟩

theorem orbit (ha : Atomic M) (n : Nat) :
    evaluate (expand M (n+3)) = read M 0 ((read M r)^[n] (seed M r)) := by
  have hs : standard (expand M (n+3)) := by rw [h.step];exact h.standard_step _
  rw [Weak.atomic_root (h.atomic ha (by omega)) hs.1 hs.2,
    h.copy 0 n (by have := h.pos;omega),h.pivot]

theorem limit (ha : Atomic M) :
    evaluate M = read M 0 ((valuation M).o (r+L)) := by
  rw [Weak.atomic_root ha h.std.1 h.std.2]
  have hl := h.len
  have hp := h.pos
  exact h.forced (fun i hi => consistent h.std.1 h.std.2 i (by omega)) (by omega)

#print axioms pivot
#print axioms orbit
#print axioms limit
end Case
end Ytosk.Inverse.Pivot

