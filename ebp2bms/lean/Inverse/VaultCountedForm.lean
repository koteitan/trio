import Inverse.VaultCountedSeed

/-! # Exact form of the row-two sequence for a counted last column -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace CountedRoot
open ALbC

variable {K : List Nat}
variable (h : Case M r L)
include h
variable (hg : Good3 M (valuation M)) (hp : par M 0 (r+L) = some r)
  (hu : ∀ i, upg M i ≠ some (r+L))
  (hn : ∀ n, Good3 (expand M (n+2)) (valuation (expand M (n+2))))
  (ht : Truncation.Outputs (M.take (r+L)))
include hg hp hu


theorem level (hk : CL M r = K ++ [r+L])
    (hn' : Good3 (expand M (n+1)) (valuation (expand M (n+1)))) :
    let V := (valuation M).v r
    let B := t2B V (valuation M) K
    let τ := valuation (expand M (n+1))
    (valuation (expand M (n+2))).o r =
      psi V (step V B (succ V) (t2W1 (expand M (n+1)) V τ r) z) z := by
  have hl := h.len
  have hx : M.length-1 = r+L := by omega
  have hz : col M (M.length-1) ≠ (0,0,0) := by
    rw [hx]; intro hh
    have := h.heights.2
    rw [e2_of_col hh] at this
    contradiction
  have hs : TRIO.srow M (M.length-1) = 2 := by
    rw [hx,TRIO.srow,← entry_eq,h.heights.2];rfl
  have hN := h.standard_step (n+2)
  have hP := h.standard_step (n+1)
  have hc := consistent h.std.1 h.std.2
  have hCN := consistent hN.1 hN.2
  have hCP := consistent hP.1 hP.2
  obtain ⟨rk,hr⟩ := rk_std h.std.1 h.std.2
  obtain ⟨_,hRN⟩ := rk_std hN.1 hN.2
  obtain ⟨_,hRP⟩ := rk_std hP.1 hP.2
  have hks : succ ((valuation M).v r) < (valuation M).v (r+L) := by
    rw [sub h hg];exact app_natT_lt_add_w _ 1
  have hd := (Nat.add_sub_of_le (anc0_e0_lt h.anc (by have := h.pos;omega)).le).symm
  have he := (Nat.add_sub_of_le (par1_entry_lt h.one).le).symm
  rw [h.step hd he (n+2)] at hCN hRN ⊢
  rw [h.step hd he (n+1)] at hCP hRP hn' ⊢
  exact direct_level h.std.1 h.std.2 hc hg hr hz hs hl h.par hp hu hk (by omega : 2 ≤ n+2)
    hCN hRN hCP hn' hRP hks

include ht hn in
theorem form (hk : CL M r = K ++ [r+L]) (n : Nat) :
    let V := (valuation M).v r
    let B := t2B V (valuation M) K
    let W := t2W1 (M.take (r+L)) V (valuation (M.take (r+L))) r
    (valuation (expand M (n+2))).o r = psi V (seqS V B W n) z := by
  induction n with
  | zero =>
    obtain ⟨_,_,_,_,hd,he⟩ := h.delta
    have h1 : expand M 1 = M.take (r+L) := by rw [h.step hd he,gexp_one_gen h.len]
    have hh := level h hg hp hu hk (n:=0) (by
      rw [show 0+1=1 by rfl,h1];exact (Truncation.erase h.std h.len hg ht).1)
    rw [show 0+1=1 by rfl,h1] at hh
    exact hh
  | succ n ih =>
    have hs := h.standard_step (n+2)
    have hh := o_cl_eq (consistent hs.1 hs.2) (hn n) (Local.recut h (by omega : 2 ≤ n+2)).size
    dsimp only at ih ⊢
    rw [ih] at hh
    have hu' := level h hg hp hu hk (n:=n+1) (hn n)
    dsimp only [t2W1] at hu'
    rw [← (psi.inj hh).2.1,← (psi.inj hh).1] at hu'
    exact hu'

#print axioms form
end CountedRoot
end Ytosk.Inverse.ThirdRow
