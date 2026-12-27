import Inverse.VaultPivotPath

/-! # Verify the substitution on the original matrix once for all iterates -/
namespace Ytosk.Inverse.Pivot
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

namespace Trace
variable {a b c s t u v w μ : T} {π : Nat → Bool}

variable {δ : Nat → Nat}
variable (g : Start μ w s)
include g

theorem moving (hi : π i = true) (h : move M π δ ρ i μ w s = true) (n : Nat) :
    (edit π ρ δ μ w s n).o i = oRhs M (edit π ρ δ μ w s n) i := by
  unfold move at h
  split at h
  · rename_i a t j L he hk
    have hk' : children M i = L.reverse ++ [j] := by
      simpa using congrArg List.reverse hk
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨ha,ho⟩,hh⟩,hn⟩,hs⟩,hj⟩ := h
    have ht := (g.valid (hole g.big hh) ho (n+δ i)).1
    rw [fsD_psi hn hs] at ht
    rw [linked hk' hj ha g n ht]
    simp only [edit,if_pos hi,he,fsD_psi hn hs]
  contradiction

theorem equations (hc : Cons M ρ) (hp : p ≤ M.length)
    (h : (List.range p).all (check M π δ ρ μ w s) = true) (n : Nat) :
    Socket.Partial M p (edit π ρ δ μ w s n) := by
  intro i hi
  have hh := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  obtain ⟨hv,ho⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨hc₁,hc₂⟩ := hc i (hi.trans_le hp)
  refine ⟨?_,hc₂.trans (same_v hv).symm⟩
  split at ho
  · exact moving g (by assumption) ho n
  · rename_i hn
    have hh' : (edit π ρ δ μ w s n).o i = ρ.o i := if_neg hn
    rw [hh',hc₁]
    unfold oRhs
    rw [same_cnt ho]
    rfl

variable (h : Case M r L d) (hp : π (r+L) = true)
  (hv : (valuation M).o (r+L) = Om (succ μ))
  (hc : (List.range (r+L)).all (check M π δ (valuation M) μ w s) = true)
  (hz : δ (r+L) = 0)
include h hp hv hc hz

theorem action (hi : i < r+L) (hπ : π i = true) (n : Nat) :
    read M i (gamS μ w s n) = fsD ((valuation M).o i) (gamS μ w s (n+δ i)) := by
  have hl := h.len
  have hh := h.forced (equations g (consistent h.std.1 h.std.2) (by omega) hc n) hi
  simp only [edit,if_pos hπ,if_pos hp,hv,hz,Nat.add_zero] at hh
  have ho : fsD (Om (succ μ)) (gamS μ w s n) = gamS μ w s n := by
    rw [Om,fsD_eq_fs (cof_omega_succ μ),fs_Om_succ]
  rw [ho] at hh
  exact hh.symm

#print axioms action
end Trace
end Ytosk.Inverse.Pivot

