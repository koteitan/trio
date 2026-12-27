import Inverse.VaultRaisedCases

/-! # A fixed prefix followed by one varying child or by a shortened repetition -/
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


def smaller : T → T → Bool
  | psi a y r, psi b t s =>
    if a = b ∧ y = t then smaller r s
    else if a = b ∧ r = z ∧ s = z then smaller y t
    else if y = z ∧ t = z ∧ r = z ∧ s = z then smaller a b
    else Short.smaller (psi a y r) (psi b t s)
  | x, y => Short.smaller x y

theorem smaller_ok (h : smaller x y = true) : Lhd z x y := by
  induction x generalizing y with
  | z => cases y <;> exact Short.smaller_ok h
  | psi a u r ia iu ir =>
    cases y with
    | z => exact Short.smaller_ok h
    | psi b t s =>
      rw [smaller] at h
      split at h
      · rename_i he
        obtain ⟨rfl,rfl⟩ := he
        exact lhd_app (psi a u z) (ir h)
      split at h
      · rename_i he
        obtain ⟨rfl,rfl,rfl⟩ := he
        exact lhd_psi _ (iu h)
      split at h
      · rename_i he
        obtain ⟨rfl,rfl,rfl,rfl⟩ := he
        exact lhd_psi_sub (ia h)
      exact Short.smaller_ok h

def Stays (B X d u : T) : Prop :=
  ∀ w, (last d = B → w ≤ X) → (∀ q ∈ summands (fs d (natT 1)), w ≤ q) →
    ∀ q ∈ summands u, w ≤ q

def Layer (B X a t y : T) (k : Nat) : Prop :=
  ∃ d u, t = psi a d z ∧ y = psi a u z ∧ cof d = .omega ∧ Band d u k ∧ Stays B X d u

theorem Layer.band (h : Layer B X a t y k) (ht : isOT t = true) : Band t y k := by
  obtain ⟨d,u,rfl,rfl,hc,hb,_⟩ := h
  have hf := Normal.omega_psi a hc
  have ho := (Normal.omega_ot ht (hf k).1 (k+1)).1
  rw [(hf _).2] at ho
  unfold Band
  rw [(hf _).2,(hf _).2]
  exact hb.collapse ho

theorem layer (hc : cof c = .omega) (h : Band c u k) (ht : isOT (psi a (app x c) z) = true)
    (he : Stays B X (app x c) (app x u)) :
    Layer B X a (psi a (app x c) z) (psi a (app x u) z) k := by
  have hz : c ≠ z := by rintro rfl;contradiction
  have hh := (cof_app x hz).trans hc
  refine ⟨_,_,rfl,rfl,hh,?_,he⟩
  have ho := (Normal.omega_ot (isOT_arg ht) hh (k+1)).1
  unfold Band
  rw [fs_app _ hz] at ho
  rw [fs_app _ hz,fs_app _ hz]
  exact h.before x ho

theorem of_wrapped (h : Wrapped a t y k) (ht : isOT t = true) (hk : 1 ≤ k) :
    Layer B X a t y k := by
  obtain ⟨p,c,u,rfl,rfl,hc,hb,hu⟩ := h
  apply layer hc hb ht
  intro w _ hh q hq
  rw [fs_app _ (show c ≠ z by rintro rfl;contradiction),summands_app] at hh
  rw [summands_app] at hq
  rcases List.mem_append.mp hq with hl|hl
  · exact hh q (List.mem_append_left _ hl)
  exact high_tail hb hu hc hk (fun q hq => hh q (List.mem_append_right _ hq)) q hl

#print axioms smaller_ok
#print axioms of_wrapped
end Layers
end Ytosk.Inverse.Horizontal
