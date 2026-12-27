import Inverse.VaultBumpsCases

/-! # Fixed points of exponentiation along a diagonal -/
namespace Ytosk.Inverse.Pivot
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

namespace Trace
variable {a b c s t u v w μ : T} {π : Nat → Bool}

namespace Raised
open Socket.Path (spine)
variable {g k : Nat}


structure Power (μ w s : T) : Prop extends Start μ w s where
  fixed : omega s = s
  large : E0 ≤ s
  high : (split (fsD w s) (Om (succ μ))).2 = z

namespace Power
variable (h : Power μ w s)
include h

theorem valid (n : Nat) : isOT (gamS μ w s n) = true :=
  gamS_ot h.ot h.big (lt_irrefl' _) (h.ok μ (lt_irrefl' _) h.ot) n

theorem single (n : Nat) : Single (gamS μ w s n) := by
  refine ⟨h.valid n,?_⟩
  cases n with
  | zero => exact h.form
  | succ n => exact ⟨_,_,rfl⟩

theorem power (n : Nat) : omega (gamS μ w s n) = gamS μ w s n := by
  cases n with
  | zero => exact h.fixed
  | succ n =>
    have hh := Trace.high h.big (.inl h.big) h.form (h.single n).2 h.high (h.growing n)
    rw [fsD_eq_fs h.big] at hh
    have hv := h.valid (n+1)
    have hl := (h.large.trans (h.growing (n+1))).not_gt
    rw [gamS] at hv hl ⊢
    exact omega_fix_nolo hv hl hh

theorem absorb (hv : v < s) (n : Nat) : add v (gamS μ w s n) = gamS μ w s n := by
  have hl := (head_le_self v).trans_lt (hv.trans_le (h.growing n))
  obtain ⟨a,b,he⟩ := (h.single n).2
  rw [he] at hl ⊢
  exact add_app_drop (B:=z) (lo:=v) (by simp [summands]) (.inr hl)

theorem evaluate_bump (hv : v < s) (n : Nat) :
    sf (add v (omega (sumN [one,omega (sumN [gamS μ w s n])]))) = gamS μ w s n := by
  rw [sumN_singleton (h.single n),h.power,
    show [one,gamS μ w s n] = [one] ++ [gamS μ w s n] from rfl,
    sumN_snoc,sumN_singleton (show Single one from ⟨rfl,z,z,rfl⟩),
    h.absorb ((by decide : one < E0).trans_le h.large),sf_ot (h.valid _),
    h.power,h.absorb hv,sf_ot (h.valid _)]

#print axioms evaluate_bump
end Power

theorem leaf (μ x : T) : fsD (Om (succ μ)) x = x := by
  rw [Om,fsD_eq_fs (cof_omega_succ μ),fs_Om_succ]

theorem double (μ x : T) : fsD (Om (Om (succ μ))) x = Om x := by
  rw [show Om (Om (succ μ)) = psi (Om (succ μ)) z z from rfl,
    fsD_sub (a':=Om (succ μ)) (by simp [Om]) (not_succ_of_cof_big (cof_omega_succ μ)),leaf];rfl
end Raised
end Trace
end Ytosk.Inverse.Pivot
