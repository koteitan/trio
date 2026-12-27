import Inverse.VaultExtensionSound

/-! # A local induction principle for all standard inputs -/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

def Step := ∀ (M : Mat) (p : Nat), standard M → p+1 = M.length → Sound (M.take p) →
  ∀ rk i, Ready M (valuation M) rk i → Parent M (valuation M) i

theorem all_iff : (∀ M, standard M → Sound M) ↔ Step := by
  constructor
  · intro h M _ hs _ _ _ i _
    have hh := (sound_iff hs).mp (h M hs)
    exact ⟨hh.1 i,hh.2 i⟩
  intro ht M hs
  suffices ∀ n N, standard N → N.length = n → Sound N from this _ _ hs rfl
  intro n
  induction n with
  | zero =>
    intro N _ hn
    refine ⟨⟨fun i hi => by omega,fun i hi => by omega,fun i hi => by omega⟩,
      fun i hi => by omega⟩
  | succ p ih =>
    intro N hs hn
    have ho := ih _ (Sibling.take hs) (lenT hn.symm)
    obtain ⟨_,hr⟩ := rk_std hs.1 hs.2
    exact ready_induction (consistent hs.1 hs.2) hr (ht _ _ hs hn.symm ho _)

#print axioms all_iff
end Ytosk.Inverse.Extension

namespace Ytosk.Inverse.Vault.Sweep
open T Forest Locate
open Principal (standard)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Replay
open BMRank (Correct rank)
variable {c : Cursor} {M : Mat} {i k n f : Nat} {P : Mat → Bool} {D : trio.State}

open ThirdRow
theorem complete_of_extension (hs : Extension.Step)
    (ht : ∀ M, residual M → ∀ r L q, RootGap M r L q → Indirect.test M r L q = true) :
    Complete :=
  complete_of_finite_tests (fun M hm => (Extension.all_iff.mpr hs M hm).1) ht

#print axioms complete_of_extension
end Ytosk.Inverse.Vault.Sweep
