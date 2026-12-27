import Inverse.VaultWalkBoth

/-! # Reduce regularity and the counted row-two case to column comparisons -/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open V3Main.SeedPF ACpF
namespace Walk
variable {f f' : ColCall} {u' : T}

def ReturnBound (M : Mat) (p i : Nat) (rk : Bool → Nat → Nat) :=
  ∀ A j y, (∃ C, CL M i = A ++ j::C ∧ C.length ≤ 1) → j ∈ CL (M.take p) i →
    (valuation (M.take p)).o j < (valuation M).o j → (valuation M).v i < (valuation M).v j → (valuation M).o j = psi ((valuation M).v j) y z →
    ∀ d k, Reentry M i j d k → rk true k < rk true i → (valuation M).v k = (valuation M).v i →
      (valuation M).o k ≤ psi ((valuation M).v i) (LimitAt (valuation M) i A j y) z

theorem clear_of_returns (H : Data M p) (h : Ready M (valuation M) rk i) (hh : Earlier M (valuation M) rk i)
    (ht : Twins M (valuation M)) (hb : ReturnBound M p i rk) : Clear M p i := by
  intro A j x y hr hx
  obtain ⟨d,k,hk,hl,hv,hlt⟩ := both H h hh ht hr hx
  obtain ⟨C,he,hc,_⟩ := hr.suffix
  exact hlt.not_ge (hb A j y ⟨C,he,hc⟩ hr.old hr.increased hr.raised hr.output d k hk hl hv)

def Comparisons := ∀ M p, standard M → p+1 = M.length → Valid (M.take p) →
  ∀ rk i, Ready M (valuation M) rk i → Earlier M (valuation M) rk i → Ties M p i ∧ ReturnBound M p i rk

theorem inspect_of_returns (ht : Matching) (hc : Comparisons) : Inspect := by
  intro M p hs hl ho rk i h hh
  obtain ⟨hp,hb⟩ := hc M p hs hl ho rk i h hh
  exact ⟨hp,clear_of_returns ⟨hs,hl,ho.1.1⟩ h hh (ht M hs) hb⟩

theorem good_of_returns (ht : Matching) (hc : Comparisons) :
    ∀ M, standard M → Good3 M (valuation M) :=
  good_iff.mpr (review ht (inspect_of_returns ht hc))

#print axioms good_of_returns
end Walk
end Ytosk.Inverse.Extension

namespace Ytosk.Inverse.Vault.Sweep
open Extension.Walk

theorem complete_of_returns (ht : Matching) (hc : Comparisons) (hb : HiddenTest) : Forest.Complete :=
  complete_of_twins ht (inspect_of_returns ht hc) hb

#print axioms complete_of_returns
end Ytosk.Inverse.Vault.Sweep

