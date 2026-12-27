import Inverse.VaultRisingCases

/-! # Iterating a substitution by a fixed summand in the last subscript -/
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


def increment : T → T
  | z => z
  | psi a b z => if isSucc b then psi a (init b) z else z
  | psi _ _ (psi a b c) => increment (psi a b c)

theorem repeat_step (h : increment s ≠ z) (n : Nat) :
    fs s (natT (n+1)) = app (fs s (natT 1)) (mulT (increment s) n) := by
  induction s with
  | z => exact (h rfl).elim
  | psi a b c _ _ ih =>
    cases c with
    | z =>
      rw [increment] at h ⊢
      split at h
      · rename_i he
        have hb : b ≠ z := by rintro rfl;contradiction
        rw [if_pos he,fs,fs,if_neg hb,if_pos he,if_neg hb,if_pos he,count_natT,count_natT,mulT,
          show mulT (psi a (init b) z) 1 = psi a (init b) z from rfl]
      exact (h rfl).elim
    | psi d e f =>
      rw [fs,fs,app_psi,increment,ih h]

structure Jump (v w s : T) (k : Nat) : Prop where
  inc : increment s ≠ z
  start : fs s (natT (k+1)) = w
  gap : sub w v = increment s
  fixed : sh v w (increment s) = increment s
  add : Ytosk.add w (increment s) = app w (increment s)
  lt : v < w
  cf : cof s = .omega

namespace Jump
variable (h : Jump v w s k)
include h

theorem next (n : Nat) : shf v w (fs s (natT (k+n+1))) = fs s (natT (k+n+2)) := by
  have hf : sh v w (mulT (increment s) n) = mulT (increment s) n := by
    induction n with
    | zero => rw [mulT,sh_z]
    | succ n ih => rw [mulT,sh_app,h.fixed,ih]
  have he (i : Nat) : fs s (natT (k+i+1)) = app w (mulT (increment s) i) := by
    rw [repeat_step h.inc,mulT_add,← app_assoc,← repeat_step h.inc k,h.start]
  rw [he n,show k+n+2 = k+(n+1)+1 by omega,he (n+1),shf,
    G.sub_app_of_ne _ (by rw [h.gap];exact h.inc),h.gap,sh_app,h.fixed,hf,
    G.add_app_right _ _ h.inc,h.add,app_assoc,mulT]

theorem move (n : Nat) : sh v w (fs (Om s) (natT (k+n+1))) = fs (Om s) (natT (k+n+2)) := by
  have hs : s ≠ z := by rintro rfl;exact h.inc rfl
  have hn : isSucc s ≠ true := by
    intro ht
    have := cof_of_isSucc ht
    rw [h.cf] at this
    contradiction
  have hl : v < fs s (natT (k+n+1)) :=
    h.lt.trans_le (h.start ▸ (Nested.increasing h.cf).monotone (by omega : k+1 ≤ k+n+1))
  simp only [Om,fs,↓reduceIte,if_neg hs,if_neg hn]
  rw [sh_psi_gt hl,h.next,sh_z]
end Jump
#print axioms Jump.move

end Stride
end Ytosk.Inverse.ThirdRow
