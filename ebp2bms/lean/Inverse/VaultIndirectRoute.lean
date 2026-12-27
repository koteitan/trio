import Inverse.VaultMiddleLimit

/-! # Finite certificates for two sides of an indirect shift orbit
Only the branch leading to the varying subscript has to be compared.
At the first strict subscript inequality, the new argument and tail are immaterial.
-/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Indirect
variable {V G X Y : T}
def target (V G : T) := add V (omega (succ G))
def level (V G : T) := add V (omega G)


inductive Route (V G : T) : T → T → Prop
  | leaf {t y c : T} : isOT t = true → V < t → t < target V G →
      Route V G (psi (target V G) z z) (psi t y c)
  | index {x y b c : T} : isOT y = true → V < lev y → Route V G x y →
      Route V G (psi x z z) (psi y b c)
  | arg {a x y c : T} : V < a → shf V (level V G) a = a → Route V G x y →
      Route V G (psi a x z) (psi a y c)
  | sum {a b x y : T} : sh V (level V G) (psi a b z) = psi a b z → Route V G x y →
      Route V G (psi a b x) (psi a b y)

def fits (V G : T) : T → T → Bool
  | psi a b c, psi d e f =>
    if c = z then
      if b = z then
        (decide (a = target V G) && isOT d && decide (V < d) && decide (d < target V G)) ||
        (isOT d && decide (V < lev d) && fits V G a d)
      else decide (a = d) && decide (V < a) && decide (shf V (level V G) a = a) && fits V G b e
    else decide (a = d) && decide (b = e) &&
      decide (sh V (level V G) (psi a b z) = psi a b z) && fits V G c f
  | _,_ => false

theorem route : ∀ {X Y}, fits V G X Y = true → Route V G X Y
  | z, _, h => by contradiction
  | psi _ _ _, z, h => by contradiction
  | psi a b c, psi d e f, h => by
    rw [fits] at h
    split at h
    · subst c
      split at h
      · subst b
        simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
        rcases h with h|h
        · rw [h.1.1.1]
          exact .leaf h.1.1.2 h.1.2 h.2
        exact .index h.1.1 h.1.2 (route h.2)
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      rw [← h.1.1.1]
      exact .arg h.1.1.2 h.1.2 (route h.2)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [← h.1.1.1,← h.1.1.2]
    exact .sum h.1.2 (route h.2)

theorem fixed (hv : isOT V = true) (hg : isOT G = true) (hl : ¬ V < lev (omega G)) :
    shf V (level V G) (target V G) = target V G := by
  have hs : isOT (level V G) = true := isOT_add hv (isOT_omega hg)
  have hvs : V < level V G := by
    obtain ⟨a,b,he⟩ := omega_psi_form G
    rw [level,he];exact lt_add_principal _ _ _
  have ht := isOT_omega (isOT_succ hg)
  have hf : sh V (level V G) (omega (succ G)) = omega (succ G) := by
    apply sh_fix ht
    obtain ⟨s,b,h₁,h₂⟩ := omega_succ_form hg
    rw [h₁] at hl
    rw [show succ G=app G one by rfl,h₂];exact hl
  have hh := add_lt_add_left V (omega_lt_omega hg (isOT_succ hg) (lt_succ_self _))
  unfold target
  rw [shf_add hv hs hvs hv ht le_rfl,shf_self,hf,level,add_omega_absorb hh]

theorem Route.shape (h : Route V G X Y) : X ≠ z ∧ isSucc X = false := by
  induction h with
  | leaf ht hv hlt =>
    exact ⟨by simp,isSucc_psi_z (.inl (lt_of_le_of_lt (z_le _) (lt_trans hv hlt)).ne')⟩
  | index _ _ _ ih => exact ⟨by simp,isSucc_psi_z (.inl ih.1)⟩
  | arg ha _ _ _ => exact ⟨by simp,isSucc_psi_z (.inl (lt_of_le_of_lt (z_le _) ha).ne')⟩
  | sum _ _ ih => exact ⟨by simp,by rw [isSucc_psi_rest _ _ _ ih.1,ih.2]⟩

#print axioms route
#print axioms fixed
end Indirect
end Ytosk.Inverse.ThirdRow
