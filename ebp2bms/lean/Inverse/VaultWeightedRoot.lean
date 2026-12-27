import Inverse.VaultWeighted

/-! # Visibility of repeated children is independent of the valuation -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Weighted
variable {W : Nat → List Nat} {R : Nat → Nat → Nat → Prop} {l l' : List Nat}

variable {c₀ s₀ t₀ : Nat}

structure Case (M : Mat) (r L : Nat) : Prop where
  std : standard M
  len : r + L + 1 = M.length
  pos : 0 < L
  par : Ytosk.par M 0 (r+L) = some r
  zero : entry M 1 (r+L) = 0

namespace Case
variable (h : Case M r L) (hn : 2 ≤ n)
include h

theorem inv : SInv M := ((sInvX_std' h.std.1).resolve_left h.std.2).toSInv

theorem e2 : entry M 2 (r+L) = 0 := h.inv.r12 _ h.zero

theorem step (n : Nat) : expand M n = copies M r L n := by
  have h₁ := h.len
  have h₂ := h.pos
  have hx : M.length-1 = r+L := by omega
  have hh := ((par0_spec _).mp h.par).2.1
  have hs : TRIO.srow M (M.length-1) = 0 := by
    rw [hx,TRIO.srow,← entry_eq,← entry_eq,h.e2,h.zero];rfl
  rw [expand_eq_gexp_t0 M n (by omega) (fun e => by
    have := e.1;rw [hx,← entry_eq] at this;omega) (by rw [hs,hx];exact h.par) hs,hx,
    Nat.add_sub_cancel_left];rfl

theorem standard_step (n : Nat) : standard (copies M r L n) := by
  rw [← h.step]
  exact (trio.step (⟨_,h.std⟩ : trio.State) n).2

theorem length (n : Nat) : (copies M r L n).length = r + n*L :=
  TRIO.gexp_length h.len


omit hn in
theorem inside (hi : i < r) : i < (copies M r L n).length := by rw [h.length];omega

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


theorem first (hg : g < r) :
    Counted (copies M r L n) g r ↔ col M r ≠ bump M g ∧ skip M r L = false := by
  have hl := h.pos
  have ht : topped (copies M r L n) r = topped (M.take (r+L)) r := by
    simpa using h.top hn (by omega : 0 < n)
  have he : upg (copies M r L n) (r-1) = upg M (r-1) :=
    upg_pre0 h.len h.pos h.par (by omega) (by omega)
  have hb : isUpg (copies M r L n) r = true ∧ topped (copies M r L n) r = true ↔
      skip M r L = true := by
    rw [skip,Bool.and_eq_true,decide_eq_true_eq,← ht,← he]
    constructor
    · exact fun hh => ⟨hh.2,h.predecessor hh.1 hh.2⟩
    rintro ⟨ht',he'⟩
    exact ⟨List.any_eq_true.mpr ⟨r-1,List.mem_range.mpr (h.inside (by omega)),by simp [he']⟩,ht'⟩
  rw [Counted,hb,copies,col_pre0 h.len h.pos h.par (by omega) (by omega),
    bump_pre0 h.len h.pos h.par (by omega) (by omega),Bool.eq_false_iff]

theorem other (hg : g < r) (hk : k+1 < n) :
    Counted (copies M r L n) g (r+(k+1)*L) ↔ col M r ≠ bump M g := by
  have hh : ¬ (isUpg (copies M r L n) (r+(k+1)*L) = true ∧
      topped (copies M r L n) (r+(k+1)*L) = true) :=
    fun hh => h.later hn hk hh.2 hh.1
  rw [Counted,and_iff_left hh,copies,col_root0 h.len h.pos h.par (by omega) hk,
    bump_pre0 h.len h.pos h.par (by omega) (by have := h.pos;omega)]

#print axioms first
#print axioms other
end Case
end Weighted
end Ytosk.Inverse.Horizontal
