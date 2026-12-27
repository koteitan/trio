import Inverse.VaultFlatValues
import Ytosk.V3T0Last

/-! # Which horizontal copies contribute to the sum? -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

def skip (M : Mat) (r L : Nat) :=
  topped (M.take (r+L)) r && decide (upg M (r-1) = some r)

namespace Case
variable (h : Case M r L) (hn : 2 ≤ n)
include h

include hn
theorem top (hk : k < n) :
    topped (copies M r L n) (r+k*L) = topped (M.take (r+L)) r := by
  simpa using topped_copy0 h.len h.pos h.par (by omega : 1 ≤ n) hk h.pos

omit hn in
theorem predecessor {j : Nat} (hu : isUpg (copies M r L n) j = true)
    (ht : topped (copies M r L n) j = true) :
    upg (copies M r L n) (j-1) = some j := by
  have hs := h.standard_step n
  have I := ((sInvX_std' hs.1).resolve_left hs.2).toSInv
  obtain ⟨q,_,he⟩ := List.any_eq_true.mp hu
  have hh : upg (copies M r L n) q = some j := by simpa using he
  by_cases hj : j = q+1
  · subst j;exact hh
  rw [I.uat _ _ hh hj] at ht;contradiction

theorem later (hk : k+1 < n) (ht : topped (copies M r L n) (r+(k+1)*L) = true) :
    isUpg (copies M r L n) (r+(k+1)*L) ≠ true := by
  intro hu
  have I := h.inv
  have he := h.predecessor hu ht
  rw [h.top hn hk] at ht
  have hl := h.pos
  have he' : r+(k+1)*L-1 = r+(k*L+(L-1)) := by rw [Nat.succ_mul];omega
  rw [copies,he',upg_copy_last0 h.len hl h.par (by omega) I.r0p I.z2 h.e2 hk] at he
  cases hs : upg M (r+(L-1)) with
  | none => rw [hs] at he;contradiction
  | some j =>
    rw [hs,Option.map_some,Option.some.injEq] at he
    have hj : j < r+L := by
      have := upg_le hs
      have hz := upg_target_e2 hs
      have hh : j ≠ r+L := by rintro rfl;rw [h.e2] at hz;omega
      omega
    split at he
    · rename_i heq
      subst j
      by_cases h₁ : L = 1
      · have hh := upg_spec hs
        obtain ⟨_,_,_,_,hh⟩ := hh
        omega
      rw [upg_r_not_topped h.len h.par I.r0p I.z2 I.sibDec I.z1c I.uab
        (by omega : 0 < L-1) (by omega) hs] at ht
      contradiction
    rw [Nat.succ_mul] at he;omega

theorem visible (hg : Ytosk.par M 0 r = some g) (hc : Counted M g r)
    (hk : k < n) (hv : k = 0 → skip M r L = false) :
    Counted (copies M r L n) g (r+k*L) := by
  have hgr := par_lt _ _ _ _ hg
  have hl := h.pos
  constructor
  · rw [copies,col_root0 h.len h.pos h.par (by omega) hk,bump_pre0 h.len h.pos h.par (by omega) (by omega)]
    exact hc.1
  rintro ⟨hu,ht⟩
  cases k with
  | succ k => exact h.later hn hk ht hu
  | zero =>
    have he := h.predecessor hu ht
    rw [h.top hn hk] at ht
    simp only [Nat.zero_mul,Nat.add_zero,copies] at he
    rw [upg_pre0 h.len h.pos h.par (by omega : 1 ≤ n) (by omega : r-1+1 < r+L)] at he
    have hh := hv rfl
    simp [skip,ht,he] at hh

theorem hidden (hr : 0 < r) (hh : skip M r L = true) (g : Nat) :
    cnt (copies M r L n) ρ g r = z := by
  rw [skip,Bool.and_eq_true,decide_eq_true_eq] at hh
  have ht := h.top hn (by omega : 0 < n)
  simp only [Nat.zero_mul,Nat.add_zero] at ht
  have hu : isUpg (copies M r L n) r = true := by
    refine List.any_eq_true.mpr ⟨r-1,List.mem_range.mpr (h.inside (by omega)),?_⟩
    have hl := h.pos
    simp only [decide_eq_true_eq]
    rw [copies,upg_pre0 h.len h.pos h.par (by omega : 1 ≤ n) (by omega : r-1+1 < r+L),hh.2]
  simp [cnt,hu,ht,hh.1]

#print axioms hidden
#print axioms visible
end Case
end Ytosk.Inverse.Horizontal

