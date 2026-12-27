import Inverse.VaultIndirectOrbit
import Inverse.VaultIndirectSandwich

/-! # Checking just the original and second matrices suffices for the root comparison -/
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


def exponent (M : Mat) (r L q : Nat) :=
  sumN (one :: ((children M q).filter (fun d => decide (d < r+L))).map (bumpTerm M (valuation M) q))

def test (M : Mat) (r L q : Nat) :=
  fits ((valuation M).v r) (exponent M r L q) (input M r) (input (expand M 2) r)

include hg in
theorem sound (gn : ∀ j, Good3 (expand M (j+2)) (valuation (expand M (j+2))))
    (ht : test M r L q = true) (k : Nat) :
    fsD ((valuation M).o r) (natT k) < (valuation (expand M (k+2))).o r ∧
      (valuation (expand M (k+2))).o r < (valuation M).o r := by
  have hr := (Local.source h).size
  have hv := hg.ot_v _ hr
  have hc := consistent h.std.1 h.std.2
  obtain ⟨hX,hJ⟩ := sInvXJ_std h.std.1 h.std.2
  obtain ⟨_,hrk⟩ := rk_std h.std.1 h.std.2
  obtain ⟨hq,hb,_⟩ := h.indirect hp hne
  have he : isOT (exponent M r L q) = true := by
    apply isOT_sumN
    intro t ht
    simp only [List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨d,_,rfl⟩
    · rfl
    exact isOT_bumpTerm hg _ _
  have hl := qn_omega_lev hX hJ hc hg hrk (by have := h.len;omega) h.par hp hq hb
  unfold test at ht
  have hd := route ht
  obtain ⟨h₁,h₂⟩ := hd.bounds hv he hl k
  have ho : (valuation M).o r = psi ((valuation M).v r) (input M r) z := o_cl_eq hc hg hr
  rw [ho,orbit h hp hne hg gn k,fsD_psi hd.shape.1 hd.shape.2]
  exact ⟨psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h₁⟩),psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h₂⟩)⟩

include hg in
theorem comparison (gn : ∀ j, Good3 (expand M (j+2)) (valuation (expand M (j+2))))
    (ht : test M r L q = true) (k : Nat) : Local.Comparison M r k 0 := by
  obtain ⟨hl,hu⟩ := sound h hp hne hg gn ht (k+1)
  unfold Local.Comparison
  rw [Nat.zero_add]
  exact ⟨hl.le,hu.le⟩

#print axioms sound
#print axioms comparison
end Indirect
end Ytosk.Inverse.ThirdRow
