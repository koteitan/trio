import Inverse.VaultPivotFrame

/-! # Normalization can advance the seeded sequence by one extra step -/
namespace Ytosk.Inverse.Pivot
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

namespace Trace
variable {a b c s t u v w μ : T} {π : Nat → Bool}

def advance (μ w s a b c t : T) :=
  let B := spArg a z b
  let P := init w
  decide (w = app P (Om (succ μ))) && decide (c = psi μ w z) &&
    decide (t = spArg a B c) && isOT (app b c) &&
    lt B w && lt (Om a) c && lt B (fs w s) &&
    (summands P).all (fun q => !(lt q (Om (succ μ))))

variable (g : Start μ w s)
include g

theorem advance_eq (h : advance μ w s a b c t = true) (n : Nat) :
    fsD t (gamS μ w s (n+1)) =
      spArg a (spArg a z b) (fsD c (gamS μ w s n)) := by
  simp only [advance,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hw,rfl⟩,rfl⟩,_⟩,hb⟩,ha⟩,hf⟩,hp⟩ := h
  let P := init w
  let x := gamS μ w s n
  have hg := g.ok _ (lt_irrefl' _) g.ot
  have hl := gamS_lt_om g.ot g.big (lt_irrefl' _) hg n
  have hn : w ≠ z := fun he => by have := g.big;rw [he] at this;contradiction
  have hh : fs w x = app P x := by
    conv => lhs;rw [hw,fs_app _ (by simp [Om]),Om,fs_Om_succ]
  have ho : isOT (psi μ (app P x) z) = true := by
    rw [← hh];exact isOT_diag_seed g.ot g.big (lt_irrefl' _) hg n
  have hb' : spArg a z b < app P x := by
    rw [← hh]
    exact (show spArg a z b < fs w s from hf).trans_le (fs_le_of_le g.big (g.growing n))
  have hr : isOT (psi μ (app P (psi (succ μ) z z)) z) = true := by
    rw [← show w = app P (psi (succ μ) z z) from hw];exact g.ot
  have htr : spArg a z b < app P (psi (succ μ) z z) ∧ Om a < psi μ (app P (psi (succ μ) z z)) z := by
    rw [← show w = app P (psi (succ μ) z z) from hw];exact ⟨hb,ha⟩
  have ht := frame_fsD_shift hr ho htr hp (lt_irrefl _) hl
    (g.pos.trans_le (g.growing n)).ne' hb'
  rw [← show w = app P (psi (succ μ) z z) from hw,← hh] at ht
  rw [fsD_here hn g.big,gamS]
  exact ht

theorem transport_next (h : advance μ w s a b c t = true) (n : Nat)
    (hot : isOT (psi a (fsD t (gamS μ w s (n+1))) z) = true) :
    sf (psi a (sf (add b (fsD c (gamS μ w s n)))) z) =
      psi a (fsD t (gamS μ w s (n+1))) z := by
  have hh := h
  simp only [advance,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨_,he⟩,_⟩,ho⟩,_⟩,_⟩,_⟩,_⟩ := hh
  have hc : HoleT μ w μ c := by
    rw [he]
    exact .inr ⟨μ,lt_irrefl' _,.here (fun he => by have := g.big;rw [he] at this;contradiction)
      g.big (lt_irrefl' _)⟩
  have hn := holeT_ne_z hc
  have ht := (g.valid (holeT_app b hn hc) ho n).1
  rw [fsD_app _ hn] at ht
  rw [add_eq_app ht,sf_ot ht,sf,sf_ot (isOT_sub hot),sf_ot ht,sf,add_z_right,sp_eq_spArg,
    spArg_app,advance_eq g h n]

#print axioms transport_next
end Trace
end Ytosk.Inverse.Pivot

