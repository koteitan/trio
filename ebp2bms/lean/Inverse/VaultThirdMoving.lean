import Inverse.VaultThirdTest

/-! # Shifting the last variable subscript inside a term -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Moving
open Normal (omega_psi omega_ot)

inductive Path : T → Prop
  | endW : Path Lift.W
  | outer {b a : T} : Path b → natT 2 ≤ a → shf z one a = a → Path (psi a b z)
  | sum {b x : T} : Path b → sh z one x = x → (∀ q ∈ summands x, Om (natT 2) ≤ q) → Path (app x b)

def path : T → Bool
  | z => false
  | psi a b c =>
    if c = z then
      if b = z then decide (a = wT)
      else decide (natT 2 ≤ a) && decide (shf z one a = a) && path b
    else decide (sh z one (psi a b z) = psi a b z) && decide (Om (natT 2) ≤ psi a b z) && path c

theorem path_of : ∀ {t}, path t = true → Path t
  | z, h => by contradiction
  | psi a b c, h => by
    rw [path] at h
    split at h
    · subst c
      split at h
      · subst b
        rw [of_decide_eq_true h]
        exact .endW
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      exact .outer (path_of h.2) h.1.1 h.1.2
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact .sum (x:=psi a b z) (path_of h.2) h.1.1 (by intro q hq;rw [List.mem_singleton.mp hq];exact h.1.2)

namespace Path
variable (h : Path b)
include h

theorem nonzero : b ≠ z := by
  induction h with
  | endW => decide
  | outer => simp
  | @sum b x _ _ _ ih => cases x <;> simp [app,ih]

theorem cofinal : cof b = .omega := by
  induction h with
  | endW => rfl
  | @outer b a _ _ _ ih => exact (omega_psi a ih 0).1
  | @sum b x hb _ _ ih => rw [cof_app _ hb.nonzero,ih]

theorem next (n : Nat) :
    sh z one (fs b (natT (n+1))) = fs b (natT (n+2)) := by
  induction h with
  | endW =>
    rw [Mountain.fs_W,Mountain.fs_W,Om,sh_psi_gt (show z < natT (n+1) from z_lt_psi ..),High.shift_nat,sh_z];rfl
  | @outer b a hb ha hf ih =>
    rw [(omega_psi a hb.cofinal _).2,(omega_psi a hb.cofinal _).2,
      sh_psi_gt ((show z < natT 2 by decide).trans_le ha),hf,ih,sh_z]
  | @sum b x hb he _ ih =>
    rw [fs_app _ hb.nonzero,fs_app _ hb.nonzero,sh_app,he,ih]

theorem stays (n : Nat) : ∀ q ∈ summands (fs b (natT (n+2))), Om (natT 2) ≤ q := by
  induction h with
  | endW =>
    rw [Mountain.fs_W]
    intro q hq
    rw [List.mem_singleton.mp hq]
    rcases n with _|n
    · exact le_rfl
    exact (psi_lt_psi_z_iff.mpr (.inl (Strip.mono (by omega : 2 < n+3)))).le
  | @outer b a hb ha _ ih =>
    rw [(omega_psi a hb.cofinal _).2]
    intro q hq
    rw [List.mem_singleton.mp hq]
    rcases (show natT 2 ≤ a from ha).eq_or_lt with he|he
    · rw [← he]
      rcases (z_le (fs b (natT (n+2)))).eq_or_lt with hh|hh
      · rw [← hh];exact le_rfl
      exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hh⟩)).le
    exact (psi_lt_psi_z_iff.mpr (.inl he)).le
  | @sum b x hb _ he ih =>
    rw [fs_app _ hb.nonzero,summands_app]
    exact fun q hq => (List.mem_append.mp hq).elim (he q) (ih q)
end Path
#print axioms path_of
#print axioms Path.next
#print axioms Path.stays
end Moving
end Ytosk.Inverse.ThirdRow
