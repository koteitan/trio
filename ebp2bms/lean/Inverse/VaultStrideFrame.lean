import Inverse.VaultStrideMove

/-! # Propagation from any positive cutoff, including a change of split at index two -/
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


theorem high (hk : 1 ≤ k) (hc : cof t = .omega) (h : (split (fs t (natT k)) w).2 = z)
    (hn : k ≤ n) : (split (fs t (natT n)) w).2 = z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction t with
  | z => contradiction
  | psi a b c ia ib ih =>
    cases c with
    | psi d e f =>
      rw [fs,split] at h ⊢
      split at h
      · contradiction
      · rename_i he;rw [if_neg he];exact ih hc h
    | z =>
      by_cases hs : isSucc b = true
      · have hb : b ≠ z := by rintro rfl;contradiction
        rw [fs,if_neg hb,if_pos hs,count_natT,mulT,app_psi,split] at h
        rw [fs,if_neg hb,if_pos hs,count_natT]
        split at h
        · contradiction
        rename_i he
        clear hn ih ia ib
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [mulT,app_psi,split,if_neg he]
          exact ih
      have hf (k : Nat) : ∃ u v, fs (psi a b z) (natT k) = psi u v z := by
        rw [fs]
        by_cases hb : b = z
        · subst b
          have ha : a ≠ z := by rintro rfl;contradiction
          have hh : isSucc a ≠ true := by intro h';simp [cof,ha,h'] at hc
          rw [if_pos rfl,if_neg ha,if_neg hh]
          exact ⟨_,_,rfl⟩
        rw [if_neg hb,if_neg hs]
        cases cof b <;> simp only <;> (try split) <;> exact ⟨_,_,rfl⟩
      obtain ⟨u,v,h₁⟩ := hf (k+1)
      obtain ⟨r,s,h₂⟩ := hf n
      have hh := (Nested.increasing hc).monotone hn
      rw [h₁,h₂] at hh
      rw [h₁,split] at h
      rw [h₂,split]
      split at h
      · contradiction
      · rename_i he
        rw [if_neg (show ¬ lt (psi r s z) w = true from fun ht => he (hh.trans_lt ht))]
        rfl


def absorb (a x : T) (k : Nat) : T → T → Bool
  | psi s y z, psi d b z =>
    decide (d = a) && decide (b = y) && decide (cof y = Cof.omega) &&
    decide (a ≤ s) && lt (spArg a z x) (fs y (natT k)) &&
    decide ((split (fs y (natT k)) (Om (succ s))).2 = z)
  | _, _ => false

def pass (a x u t : T) (k : Nat) :=
  isOT t && isOT u && decide (cof u = Cof.omega) &&
    (Horizontal.frame a x u t || (isOT (app x u) && absorb a x k u t))

theorem through (he : pass a x u t k = true) (hk : 1 ≤ k) (hn : k ≤ n) :
    fs u (natT n) < u ∧
    sf (psi a (sf (add x (fs u (natT n)))) z) = fs t (natT n) := by
  simp only [pass,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨ht,hu⟩,hc⟩,he⟩ := he
  refine ⟨(omega_ot hu hc n).2,?_⟩
  rcases he with he|⟨hx,he⟩
  · obtain ⟨ho,hh⟩ := Horizontal.through he ht n (by omega)
    rw [add_eq_app ho,sf_ot ho,hh]
  unfold absorb at he
  split at he
  · rename_i s y d b
    simp only [Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,hb⟩,ha⟩,hl⟩,hh⟩ := he
    have hl' : spArg d z x < fs b (natT n) :=
      lt_of_lt_of_le hl ((Nested.increasing hb).monotone hn)
    have hu' := (omega_ot hu hc n).1
    have hx' := (omega_ot hx ((cof_app x (by simp)).trans hc) n).1
    rw [fs_app _ (by simp),(omega_psi s hb _).2] at hx'
    rw [(omega_psi s hb _).2] at hu' ⊢
    have hg : Om d < psi s (fs b (natT n)) z :=
      (le_psi_sub ha).trans_lt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(z_le _).trans_lt hl'⟩))
    have hs := high hk hb hh hn
    have hf := split_app (Om (succ s)) (fs b (natT n))
    rw [hs,app_z_right] at hf
    rw [add_eq_app hx',sf_ot hx',sf_psi_spArg (isOT_sub ht) hx',spArg_app,(omega_psi d hb _).2]
    change psi d (step d (spArg d z x) s (fs b (natT n)) z) z = _
    rw [step,if_pos ⟨hl',hg⟩,H_eq hu']
    unfold Om at hs hf
    simp [hs,hf]
  contradiction

#print axioms through

end Stride
end Ytosk.Inverse.ThirdRow
