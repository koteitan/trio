import Inverse.VaultReadyProbe

/-! # A first regularity failure must involve a column strictly before the end -/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

def Scan := ∀ M p, standard M → p+1 = M.length → Sound (M.take p) →
  ∀ rk i, Ready M (valuation M) rk i → Probe M p i

theorem scan_iff : Scan ↔ Step := by
  constructor
  · intro h M p hs hl ht rk i hi
    have ho := (sound_iff (Sibling.take hs)).mp ht
    exact (Data.mk hs hl ht.1).parent hi ho.1 (h M p hs hl ht rk i hi)
  intro h M p hs hl ht rk i hi
  exact probe_of_parent (h _ _ hs hl ht rk i hi) p

theorem all_sound : (∀ M, standard M → Sound M) ↔ Scan := all_iff.trans scan_iff.symm

#print axioms all_sound
end Ytosk.Inverse.Extension

namespace Ytosk.Inverse.Vault.Sweep
open T Forest Locate
open Principal (standard)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Replay
open BMRank (Correct rank)
variable {c : Cursor} {M : Mat} {i k n f : Nat} {P : Mat → Bool} {D : trio.State}

open ThirdRow

theorem complete_of_scan (hs : Extension.Scan)
    (ht : ∀ M, residual M → ∀ r L q, RootGap M r L q → Indirect.test M r L q = true) :
    Complete :=
  complete_of_extension (Extension.scan_iff.mp hs) ht

#print axioms complete_of_scan
end Ytosk.Inverse.Vault.Sweep
