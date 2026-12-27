import Inverse.VaultSeedPair

/-! # Transferring a certificate from the prefix to a longer initial argument -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Indirect
variable (h : Case M r L) (hp : par M 0 (r+L) = some q) (hne : q ≠ r)
  (hg : Good3 M (valuation M)) (hn : 2 ≤ n)
include h hp hne



variable {V G X Y B : T}
omit h hp hne in
theorem Route.more (hd : Route V G X B) (w : T) : Route V G X (app B w) := by
  induction hd with
  | leaf ht hv hlt => exact .leaf ht hv hlt
  | index ht hv hd ih => exact .index ht hv hd
  | arg ht hv hd ih => exact .arg ht hv hd
  | sum hf hd ih => exact .sum hf ih

omit h hp hne in
theorem Route.interval (hd : Route V G X B) (hv : isOT V = true) (hg : isOT G = true)
    (hl : ¬ V < lev (omega G)) (hb : isOT B = true) (hy : isOT Y = true)
    (hby : B ≤ Y) (hup : Y ≤ sh V (level V G) B ∨ ∃ u, Y = app B u) (k : Nat) :
    fsD X (natT k) < shIt V (level V G) Y k ∧ shIt V (level V G) Y k < X := by
  rcases hup with hu|⟨w,rfl⟩
  · let S := level V G
    have hs : isOT S = true := isOT_add hv (isOT_omega hg)
    have hvs : V < S := by
      obtain ⟨a,b,he⟩ := omega_psi_form G
      unfold S level
      rw [he];exact lt_add_principal _ _ _
    have hot (t : T) (ho : isOT t = true) (n : Nat) : isOT (shIt V S t n) = true := by
      induction n with
      | zero => exact ho
      | succ n ih => exact isOT_sh hv hs hvs ih
    have hh : shIt V S B k ≤ shIt V S Y k ∧ shIt V S Y k ≤ shIt V S B (k+1) := by
      induction k with
      | zero => exact ⟨hby,hu⟩
      | succ n ih =>
        exact ⟨sh_le_sh hv hs hvs.le (hot B hb n) (hot Y hy n) ih.1,
          sh_le_sh hv hs hvs.le (hot Y hy n) (hot B hb (n+1)) ih.2⟩
    exact ⟨(hd.bounds hv hg hl k).1.trans_le hh.1,hh.2.trans_lt (hd.bounds hv hg hl (k+1)).2⟩
  exact (hd.more w).bounds hv hg hl k

#print axioms Route.interval

end Indirect
end Ytosk.Inverse.ThirdRow

