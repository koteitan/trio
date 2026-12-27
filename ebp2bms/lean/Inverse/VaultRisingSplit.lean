import Inverse.VaultRisingStep

/-! # The prefix exposed by normalization is constant throughout an interval -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Rising
open Ladder (base offset suffix)
open Horizontal.Short (Band Between)


theorem inside (hc : cof y = .omega) (ho : isOT y = true)
    (hh : (split y w).2 ≠ z) (hn : 1 ≤ n)
    (hl : fs y (natT n) ≤ u) (hu : u < y) :
    (split u w).1 = (split y w).1 ∧ (split u w).2 ≠ z := by
  have ha := Horizontal.cut hc ho hh hn
  rcases hl.eq_or_lt with rfl|hl
  · exact ha
  have ht := split_mono w hl
  have hb := split_mono w hu
  rw [ha.1] at ht
  rcases ht with ht|⟨he,ht⟩
  · rcases hb with hb|hb
    · exact (lt_irrefl _ (ht.trans hb)).elim
    exact (ht.ne hb.1.symm).elim
  exact ⟨he.symm,((z_le _).trans_lt ht).ne'⟩

theorem shape (h : Band (psi s y z) (psi a u z) n) (hc : cof y = .omega) (ho : isOT y = true) :
    a = s ∧ fs y (natT n) ≤ u ∧ u < y := by
  have hl := h.low
  have ht := h.high.1
  rw [(Normal.omega_psi s hc _).2] at hl ht
  have he : a = s := by
    rcases lt_trichotomy a s with h'|h'|h'
    · exact (hl.not_gt (psi_lt_psi_z_iff.mpr (.inl h'))).elim
    · exact h'
    exact (lt_irrefl _ (ht.trans (psi_lt_psi_z_iff.mpr (.inl h')))).elim
  subst a
  refine ⟨rfl,le_of_not_gt fun hu => hl.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hu⟩)),?_⟩
  have hu := ((psi_lt_psi_z_iff.mp ht).resolve_left (lt_irrefl _)).2
  exact hu.trans (Normal.omega_ot ho hc _).2

def expose (a x c t : T) :=
  match c with
  | psi s y z =>
    let w := Om (succ s)
    decide (cof y = Cof.omega) && decide ((split y w).2 ≠ z) &&
    decide (a ≤ s) && lt (spArg a z x) (fs y (natT 1)) &&
    isOT (app x c) && decide (t = psi a (app (split y w).1 c) z)
  | _ => false

/-- The entire argument, except for its last principal term, is unchanged. -/
def Wrapped (a t y : T) (k : Nat) : Prop :=
  ∃ p c u, t = psi a (app p c) z ∧ y = psi a (app p u) z ∧
    cof c = .omega ∧ Band c u k ∧ (∃ d m, u = psi d m z)

theorem Wrapped.band (h : Wrapped a t y k) (ht : isOT t = true) : Band t y k := by
  obtain ⟨p,c,u,rfl,rfl,hc,hb,_⟩ := h
  have hz : c ≠ z := by rintro rfl;contradiction
  have hf := Normal.omega_psi a ((cof_app p hz).trans hc)
  have ho := (Normal.omega_ot ht (hf k).1 (k+1)).1
  rw [(hf _).2,fs_app _ hz] at ho
  unfold Band
  rw [(hf _).2,(hf _).2,fs_app _ hz,fs_app _ hz]
  exact (hb.before _ (isOT_arg ho)).collapse ho

theorem plain (he : Horizontal.Short.passive a x c t = true) (ht : isOT t = true)
    (h : Band c b n) (hb : ∃ d u, b = psi d u z) :
    Wrapped a t (sf (psi a (sf (add x b)) z)) n := by
  obtain ⟨hv,hs⟩ := Horizontal.Short.pass he ht h
  simp only [Horizontal.Short.passive,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨hc,ho⟩,rfl⟩ := he
  have hw : Wrapped a (psi a (app (spArg a z x) c) z) (psi a (app (spArg a z x) b) z) n :=
    ⟨_,_,_,rfl,rfl,hc,h,hb⟩
  have hh := hw.band ht
  rw [add_eq_app hv,sf_ot hv,sf_psi_spArg (isOT_sub ht) hv,spArg_app,← sp_eq_spArg,sp_fold _ _ hh.ot]
  exact hw

theorem expose_ok (he : expose a x c t = true) (ht : isOT t = true) (hn : 1 ≤ n)
    (h : Band c b n) (hb : ∃ d u, b = psi d u z) :
    Wrapped a t (sf (psi a (sf (add x b)) z)) n := by
  unfold expose at he
  split at he
  · rename_i s y
    simp only [Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨⟨hc,hh⟩,ha⟩,hf⟩,ho⟩,rfl⟩ := he
    obtain ⟨d,u,rfl⟩ := hb
    have hy := isOT_arg (isOT_app_right ho)
    obtain ⟨rfl,hl,hu⟩ := shape h hc hy
    have hp := inside hc hy hh hn hl hu
    have hm : spArg a z x < u := lt_of_lt_of_le hf (((Nested.increasing hc).monotone hn).trans hl)
    have hg : Om a < psi d u z :=
      (le_psi_sub ha).trans_lt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(z_le _).trans_lt hm⟩))
    have hz : psi d y z ≠ z := by simp
    have hw := (Normal.omega_psi d hc 0).1
    have hc' : cof (app x (psi d y z)) = .omega := (cof_app x hz).trans hw
    have hv := (Normal.omega_ot ho hc' (n+1)).1
    rw [fs_app _ hz] at hv
    have hx := (h.before x hv).ot
    rw [add_eq_app hx,sf_ot hx,sf_psi_spArg (isOT_sub ht) hx,spArg_app]
    change Wrapped a _ (psi a (step a (spArg a z x) d u z) z) _
    unfold Om at hp
    rw [step,if_pos ⟨hm,hg⟩,H_eq h.ot,hp.1,if_neg hp.2]
    exact ⟨_,_,_,rfl,rfl,hw,h,⟨_,_,rfl⟩⟩
  contradiction

#print axioms expose_ok
end Rising
end Ytosk.Inverse.ThirdRow
