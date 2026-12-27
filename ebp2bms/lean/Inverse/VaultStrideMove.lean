import Inverse.VaultStride

/-! # An arbitrary nest of fixed prefixes and subscripts around a moving index -/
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


def jump (v w s : T) (k : Nat) :=
  decide (increment s ≠ z) && decide (fs s (natT (k+1)) = w) &&
    decide (sub w v = increment s) && decide (sh v w (increment s) = increment s) &&
    decide (add w (increment s) = app w (increment s)) && lt v w && decide (cof s = Cof.omega)

def moves (v w : T) (k : Nat) : T → Bool
  | z => false
  | psi a b c =>
    if c = z then
      if b = z then jump v w a k
      else decide (cof b = Cof.omega) && lt v a && decide (shf v w a = a) && moves v w k b
    else decide (sh v w (psi a b z) = psi a b z) && moves v w k c

theorem move (n : Nat) : ∀ {t}, moves v w k t = true →
    sh v w (fs t (natT (k+n+1))) = fs t (natT (k+n+2))
  | z, h => by contradiction
  | psi a b c, h => by
    rw [moves] at h
    split at h
    · subst c
      split at h
      · subst b
        simp only [jump,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨hi,he⟩,hg⟩,hf⟩,ha⟩,hl⟩,hc⟩ := h
        exact (show Jump v w a k from ⟨hi,he,hg,hf,ha,hl,hc⟩).move n
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨hc,hl⟩,he⟩,h⟩ := h
      rw [(omega_psi a hc _).2,(omega_psi a hc _).2,sh_psi_gt (show v < a from hl),he,
        move n h,sh_z]
    next hn =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      change sh v w (fs (app (psi a b z) c) _) = fs (app (psi a b z) c) _
      rw [fs_app _ hn,fs_app _ hn,sh_app,h.1,move n h.2]

theorem update (h : moves v w k b = true) (hc : cof b = .omega) (n : Nat) :
    shO v w (fs (psi v b z) (natT (k+n+2))) = fs (psi w b z) (natT (k+n+3)) := by
  rw [(omega_psi v hc _).2,(omega_psi w hc _).2,shO,shf_self,sh_z]
  exact congrArg (fun x => psi w x z) (move (n+1) h)

#print axioms update

end Stride
end Ytosk.Inverse.ThirdRow
