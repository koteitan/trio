import Inverse.VaultPivotSplit

/-! # Transport of the normalized argument both above and below the diagonal point -/
namespace Ytosk.Inverse.Pivot
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

namespace Trace
variable {a b c s t u v w μ : T} {π : Nat → Bool}


def rewrite (s a b t : T) : T → Bool
  | psi u v z =>
    let w := psi (succ u) z z
    lt b v && lt (Om a) (psi u v z) && lt b (fsD v s) &&
      decide (t = spArg a b (psi u v z)) &&
      (decide ((split v w).2 ≠ z) || decide ((split (fsD v s) w).2 = z))
  | _ => false

def test (μ w s a b c t : T) : Bool :=
  held μ w c && isOT (app b c) &&
    (decide (t = app (spArg a z b) c) || rewrite s a (spArg a z b) t c)


variable (g : Start μ w s)
include g
theorem normalize (h : rewrite s a b t c = true) (hc : HoleT μ w μ c)
    (ho : isOT c = true) (n : Nat) :
    fsD t (gamS μ w s n) = spArg a b (fsD c (gamS μ w s n)) := by
  unfold rewrite at h
  split at h
  · rename_i u v
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hb,ha⟩,hfs⟩,ht⟩,h⟩ := h
    rw [ht]
    have hv : v ≠ z := (lt_of_le_of_lt (z_le _) (show b < v from hb)).ne'
    have hu := holeT_arg hv hc g.big
    have hm := (show b < fsD v s from hfs).trans_le (mono hu (g.growing n))
    have ht := g.valid hc ho n
    have hs := holeT_not_succ hu
    by_cases he : (split v (psi (succ u) z z)).2 = z
    · have hf' := h.resolve_left (not_not.mpr he)
      have hform : ∃ a v, gamS μ w s n = psi a v z := by
        cases n with
        | zero => exact g.form
        | succ n => exact ⟨_,_,rfl⟩
      exact frame_fsD_trig0' ho hs ht ⟨hb,ha⟩ he (high g.big hu g.form hform hf' (g.growing n)) hm
    exact frame_fsD_trig' ho hs ht ⟨hb,ha⟩ he
      (lo_ne_z_of_holeT (g.pos.trans_le (g.growing n)).ne' hu he) hm
  contradiction

theorem transport (h : test μ w s a b c t = true) (n : Nat)
    (hot : isOT (psi a (fsD t (gamS μ w s n)) z) = true) :
    sf (psi a (sf (add b (fsD c (gamS μ w s n)))) z) = psi a (fsD t (gamS μ w s n)) z := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hc,ho⟩,h⟩ := h
  have hh := hole g.big hc
  have hn := holeT_ne_z hh
  have ht := (g.valid (holeT_app b hn hh) ho n).1
  rw [fsD_app _ hn] at ht
  rw [add_eq_app ht,sf_ot ht,sf,sf_ot (isOT_sub hot),sf_ot ht,sf,add_z_right,sp_eq_spArg,spArg_app]
  rcases h with rfl|h
  · rw [fsD_app _ hn] at hot ⊢
    rw [← sp_eq_spArg,sp_fold _ _ hot]
  rw [normalize g h hh (isOT_app_right ho) n]

#print axioms transport
end Trace
end Ytosk.Inverse.Pivot

