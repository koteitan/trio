import Inverse.VaultIndirectRoute

/-! # Each route sandwiches the whole orbit between a fundamental sequence and its limit -/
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


theorem through_sum (hf : sh V s (psi a b z) = psi a b z) (c : T) (k : Nat) :
    shIt V s (psi a b c) k = psi a b (shIt V s c k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [shIt,ih,shIt]
    change sh V s (app (psi a b z) (shIt V s c k)) = _
    rw [sh_app,hf];rfl

theorem through_arg (ha : V < a) (hf : shf V s a = a) (b c : T) (k : Nat) :
    shIt V s (psi a b c) k = psi a (shIt V s b k) (shIt V s c k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [shIt,ih,sh_psi_gt ha,hf,shIt,shIt]

theorem through_sub (hv : isOT V = true) (hg : isOT G = true)
    (hl : ¬ V < lev (omega G)) (ht : isOT t = true) (htv : V < t)
    (hlt : t < target V G) (y c : T) (k : Nat) :
    let S := level V G
    shIt V S (psi t y c) k = psi (tqN V S t k) (shIt V S y k) (shIt V S c k) ∧
    fsD (target V G) (natT k) < tqN V S t k ∧ tqN V S t k < target V G := by
  have hs : isOT (level V G) = true := isOT_add hv (isOT_omega hg)
  have hvs : V < level V G := by
    obtain ⟨a,b,he⟩ := omega_psi_form G
    rw [level,he];exact lt_add_principal _ _ _
  have hu : isOT (target V G) = true := isOT_add hv (isOT_omega (isOT_succ hg))
  induction k with
  | zero => exact ⟨rfl,ALbB.fsD_lt_tqN' hv hg ht htv 0,hlt⟩
  | succ k ih =>
    obtain ⟨ho,hh,_⟩ := tqN_facts hv hs hvs htv ht k
    have h₁ := shf_lt_shf hv hs hvs.le ho hu hh.le ih.2.2
    rw [fixed hv hg hl] at h₁
    refine ⟨?_,ALbB.fsD_lt_tqN' hv hg ht htv (k+1),h₁⟩
    rw [shIt,ih.1,sh_psi_gt hh,tqN,shIt,shIt]

theorem through_index (hv : isOT V = true) (hg : isOT G = true)
    (hy : isOT Y = true) (hh : V < lev Y) (b c : T) (k : Nat) :
    let S := level V G
    shIt V S (psi Y b c) k = psi (shIt V S Y k) (shIt V S b k) (shIt V S c k) ∧
      isOT (shIt V S Y k) = true ∧ V < lev (shIt V S Y k) := by
  have hs : isOT (level V G) = true := isOT_add hv (isOT_omega hg)
  have hvs : V < level V G := by
    obtain ⟨a,d,he⟩ := omega_psi_form G
    rw [level,he];exact lt_add_principal _ _ _
  induction k with
  | zero => exact ⟨rfl,hy,hh⟩
  | succ k ih =>
    obtain ⟨he,ho,hl⟩ := ih
    have hn : shIt V (level V G) Y k ≠ z := by
      intro hz;rw [hz] at hl;exact T.not_lt_z _ hl
    refine ⟨?_,isOT_sh hv hs hvs ho,?_⟩
    · rw [shIt,he,sh_psi_gt (hl.trans (lev_lt_of_ne_z hn)),shf_eq_sh hv hs hvs hl,shIt,shIt,shIt]
    rw [shIt]
    cases ht : shIt V (level V G) Y k with
    | z => exact (hn ht).elim
    | psi a x c =>
      rw [ht,lev_psi] at hl
      rw [ht] at ho
      rw [sh_psi_gt hl,lev_psi]
      exact hvs.trans (lt_shf hv hs hvs.le (isOT_sub ho) hl)

theorem Route.bounds (h : Route V G X Y) (hv : isOT V = true) (hg : isOT G = true)
    (hl : ¬ V < lev (omega G)) (k : Nat) :
    fsD X (natT k) < shIt V (level V G) Y k ∧ shIt V (level V G) Y k < X := by
  induction h with
  | @leaf t y c ht htv hlt =>
    obtain ⟨he,h₁,h₂⟩ := through_sub hv hg hl ht htv hlt y c k
    have hn := (lt_of_le_of_lt (z_le _) (lt_trans htv hlt)).ne'
    rw [he,fsD_sub hn (ALbB.isSucc_add_omega_succ hg V)]
    exact ⟨T.psi_lt_psi.mpr (.inl h₁),T.psi_lt_psi.mpr (.inl h₂)⟩
  | @index x y b c hy hh hxy ih =>
    rw [(through_index hv hg hy hh b c k).1,fsD_sub hxy.shape.1 hxy.shape.2]
    exact ⟨T.psi_lt_psi.mpr (.inl ih.1),T.psi_lt_psi.mpr (.inl ih.2)⟩
  | @arg a x y c ha hf hxy ih =>
    rw [through_arg ha hf,fsD_psi hxy.shape.1 hxy.shape.2]
    exact ⟨T.psi_lt_psi.mpr (.inr (.inl ⟨rfl,ih.1⟩)),T.psi_lt_psi.mpr (.inr (.inl ⟨rfl,ih.2⟩))⟩
  | @sum a b x y hf hxy ih =>
    rw [through_sum hf]
    change fsD (app (psi a b z) x) _ < _ ∧ _
    rw [fsD_app _ hxy.shape.1]
    exact ⟨T.psi_lt_psi.mpr (.inr (.inr ⟨rfl,rfl,ih.1⟩)),T.psi_lt_psi.mpr (.inr (.inr ⟨rfl,rfl,ih.2⟩))⟩

#print axioms Route.bounds
end Indirect
end Ytosk.Inverse.ThirdRow
