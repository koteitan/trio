import Inverse.VaultPivotPass

/-! # From a finite path test to a bound for every index -/
namespace Ytosk.Inverse.Pivot
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

namespace Trace
variable {a b c s u v w μ : T} {π : Nat → Bool}

variable {δ : Nat → Nat}
structure Route (M : Mat) (r L : Nat) (π : Nat → Bool) (δ : Nat → Nat) (μ w s : T) : Prop where
  start : Start μ w s
  leaf : π (r+L) = true
  top : π 0 = true
  mid : π r = true
  value : (valuation M).o (r+L) = Om (succ μ)
  branch : (valuation M).o r = psi μ w z
  first : seed M r = s
  last_zero : δ (r+L) = 0
  mid_zero : δ r = 0
  path : (List.range (r+L)).all (check M π δ (valuation M) μ w s) = true
  diag : locate μ w (evaluate M) = true
  ot : isOT (evaluate M) = true

namespace Route
variable (h : Case M r L d) (t : Route M r L π δ μ w s)
include h t

theorem iter (n : Nat) : (read M r)^[n] (seed M r) = gamS μ w s n := by
  induction n with
  | zero => exact t.first
  | succ n ih =>
    have hp := h.pos
    have hn : w ≠ z := by intro he;have := t.start.big;rw [he] at this;contradiction
    rw [Function.iterate_succ_apply',ih,action t.start h t.leaf t.value t.path t.last_zero
      (show r < r+L by omega) t.mid n,t.mid_zero,Nat.add_zero,t.branch,fsD_here hn t.start.big,gamS]

variable (ha : Atomic M)
include ha

theorem series (n : Nat) : evaluate (expand M (n+3)) = fsD (evaluate M) (gamS μ w s (n+δ 0)) := by
  have hp := h.pos
  rw [h.orbit ha,t.iter h,action t.start h t.leaf t.value t.path t.last_zero (show 0 < r+L by omega) t.top n,
    Weak.atomic_root ha h.std.1 h.std.2]

theorem bounds (n : Nat) :
    fs (evaluate M) (natT n) ≤ evaluate (expand M (n+3)) ∧
    evaluate (expand M (n+3)) < evaluate M := by
  rw [t.series h ha n]
  have ht := t.start.bounds t.diag t.ot n
  have hg := t.start.ok μ (lt_irrefl' _) t.start.ot
  have hle := (strictMono_nat_of_lt_succ
    (gamS_mono t.start.ot t.start.big (lt_irrefl' _) hg)).monotone (Nat.le_add_right n (δ 0))
  exact ⟨ht.1.trans (mono (.inr (point t.start.big t.diag)) hle),
    (t.start.bounds t.diag t.ot _).2⟩

theorem covers : Remaining.At M :=
  ⟨t.ot,fun n => ⟨n+3,by omega,t.bounds h ha n⟩⟩

#print axioms series
#print axioms covers
end Route
end Trace
end Ytosk.Inverse.Pivot

