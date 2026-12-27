import Inverse.VaultLayers

/-! # The first visible summand and the exceptional final summand -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Layers
open Short (Band Between)
open ThirdRow.Rising (Wrapped high_tail plain expose expose_ok erase)
variable {B X : T}


def first (d : Nat) (a x B t : T) :=
  isOT (app x B) && decide (t = psi a (app (lead t) B) z) &&
    decide (spArg a (spArg a z x) (fs B (natT 1)) = app (lead t) (fs B (natT d)))

theorem enter (he : first d a x B t = true) (ht : isOT t = true)
    (hs : ∀ i, fs B (natT i) = mulT y i) (hb : last B = B)
    (hx : Single X) (hd : Lhd z X y) (hc : cof B = .omega) (k : Nat) :
    isOT (app x (app (mulT y (k+1)) X)) = true ∧
      Layer B X a t (sf (psi a (app x (app (mulT y (k+1)) X)) z)) (k+d) := by
  let p := lead t
  simp only [first,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨ho,he⟩,hp⟩ := he
  change t = psi a (app p B) z at he
  change _ = app p _ at hp
  rw [he] at ht ⊢
  have hz : B ≠ z := by rintro rfl;contradiction
  have band (i) : Band B (app (mulT y i) X) i := by
    have hu := (Normal.omega_ot (isOT_app_right ho) hc (i+1)).1
    unfold Band
    rw [hs] at hu
    rw [hs,hs]
    exact Short.middle hx.1 hd i hu
  have hv := (Normal.omega_ot ho ((cof_app x hz).trans hc) (k+2)).1
  rw [fs_app _ hz] at hv
  have hh := ((band (k+1)).before x hv).ot
  refine ⟨hh,?_⟩
  have h := band (k+d)
  have hl : Stays B X (app p B) (app p (app (mulT y (k+d)) X)) := by
    intro w hw hm q hq

    have hw' := hw (by rw [last_app _ hz,hb])
    rw [fs_app _ hz,summands_app] at hm
    rw [summands_app,summands_app] at hq
    rcases List.mem_append.mp hq with hl|hl
    · exact hm q (List.mem_append_left _ hl)
    obtain ⟨_,d,u,rfl⟩ := hx
    rcases List.mem_append.mp hl with hl|hl
    · exact hw'.trans (summand_ge_of_app h.ot hl)
    rw [List.mem_singleton.mp hl];exact hw'
  have hL := layer hc h ht hl
  have hY := (hL.band ht).ot
  rw [hs,hs] at hp
  have heq : sf (psi a (app x (app (mulT y (k+1)) X)) z) =
      psi a (app p (app (mulT y (k+d)) X)) z := by
    have hf : mulT y (k+1) = app (mulT y 1) (mulT y k) := by rw [← mulT_add,Nat.add_comm]
    have hg : mulT y (k+d) = app (mulT y d) (mulT y k) := by rw [← mulT_add,Nat.add_comm]
    rw [sf_psi_spArg (isOT_sub ht) hh,spArg_app,hf,app_assoc,spArg_app,hp,← sp_eq_spArg]
    rw [hg,app_assoc,← app_assoc p] at hY
    rw [sp_fold _ _ hY,hg,app_assoc,app_assoc]
  rw [heq]
  exact hL

#print axioms enter
end Layers
end Ytosk.Inverse.Horizontal
