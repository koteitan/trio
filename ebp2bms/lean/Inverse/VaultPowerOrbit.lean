import Inverse.VaultPowerPlug

/-! # Diagonal orbits with an arbitrary positive number of advances per block -/
namespace Ytosk.Inverse.Pivot
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

namespace Trace
variable {a b c s u v w μ : T} {π : Nat → Bool}

namespace Raised
open Socket.Path (spine)
variable {g k : Nat}


structure Orbit (M : Mat) (r k i : Nat) (μ w s : T) : Prop where
  start : Start μ w s
  seed_eq : seed M r = s
  next : ∀ n, read M r (gamS μ w s n) = gamS μ w s (n+k+1)
  root : ∀ n, read M 0 (gamS μ w s n) = fsD (evaluate M) (gamS μ w s (n+i))
  diag : locate μ w (evaluate M) = true
  ot : isOT (evaluate M) = true

namespace Orbit
variable (t : Orbit M r k i μ w s)
include t

theorem iter (n : Nat) : (read M r)^[n] (seed M r) = gamS μ w s (n*(k+1)) := by
  induction n with
  | zero => rw [Nat.zero_mul];exact t.seed_eq
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,t.next,Nat.succ_mul,Nat.add_assoc]

variable (h : Case M r L d) (ha : Atomic M)
include h ha

theorem series (n : Nat) :
    evaluate (expand M (n+3)) = fsD (evaluate M) (gamS μ w s (n*(k+1)+i)) := by
  rw [h.orbit ha,t.iter,t.root]

theorem covers : Remaining.At M := by
  refine ⟨t.ot,fun n => ⟨n+3,by omega,?_⟩⟩
  rw [t.series h ha]
  have hg := t.start.ok μ (lt_irrefl' _) t.start.ot
  have hle := (strictMono_nat_of_lt_succ
    (gamS_mono t.start.ot t.start.big (lt_irrefl' _) hg)).monotone
    (show n ≤ n*(k+1)+i by rw [Nat.mul_succ];omega)
  exact ⟨(t.start.bounds t.diag t.ot n).1.trans (mono (.inr (point t.start.big t.diag)) hle),
    (t.start.bounds t.diag t.ot _).2⟩

#print axioms covers
end Orbit

variable {δ : Nat → Nat}

def rows (M : Mat) (π : Nat → Bool) (δ : Nat → Nat) (ρ : Valn) (μ w s : T) (p g j : Nat) :=
  atParent M π δ ρ μ s p g j && π p && decide (δ p = 0) && decide (ρ.o p = Om (succ μ)) &&
    (List.range p).all (fun i => decide (i = g) || other M π δ ρ μ w s g i)

theorem action (h : Case M r L d) (t : Power μ w s)
    (hr : rows M π δ (valuation M) μ w s (r+L) g j = true)
    (hi : i < r+L) (hπ : π i = true) (n : Nat) :
    read M i (gamS μ w s n) = fsD ((valuation M).o i) (gamS μ w s (n+δ i)) := by
  have hl := h.len
  simp only [rows,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨he,hp⟩,hz⟩,hv⟩,hr⟩ := hr
  have hs : Socket.Partial M (r+L) (plug π (valuation M) δ μ w s n g) := by
    intro k hk
    by_cases hh : k = g
    · subst k;exact changed t he hp hz hv n
    have hx := List.all_eq_true.mp hr k (List.mem_range.mpr hk)
    simp only [hh,decide_false,Bool.false_or] at hx
    exact same t (consistent h.std.1 h.std.2) (by omega) hh hx n
  have hh := h.forced hs hi
  simp only [plug,edit,if_pos hπ,if_pos hp,hv,hz,Nat.add_zero,leaf] at hh
  exact hh.symm
#print axioms action
end Raised
end Trace
end Ytosk.Inverse.Pivot
