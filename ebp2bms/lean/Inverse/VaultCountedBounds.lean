import Inverse.VaultCountedForm

/-! # Both bounds for a counted last column in row two -/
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

include ht hn in
theorem bounds (k : Nat) :
    let X := (valuation M).o r
    let Y := (valuation (expand M (k+2))).o r
    fsD X (natT k) < Y ∧ Y < X := by
  have hl := h.len
  have hx : r+L < M.length := by omega
  have hh := par1_entry_lt h.one
  have hb : col M (r+L) ≠ bump M r := by
    intro he
    have := e1_of_col (show col M (r+L) = (entry M 0 r+1,entry M 1 r,1) from he)
    omega
  have hcnt := counted_r_x hl h.pos hp hu hb
  have hc : r+L ∈ CL M r := List.mem_filter.mpr
    ⟨mem_children_iff.mpr ⟨hx,hp⟩,decide_eq_true hcnt⟩
  obtain ⟨K,hk⟩ : ∃ K, CL M r = K ++ [r+L] :=
    ⟨_,split_last_max _ _ (cl_sorted M r) hc (fun d hd => by
      have := (mem_children (cl_mem_children hd)).2;omega)⟩
  obtain ⟨hX,hJ⟩ := sInvXJ_std h.std.1 h.std.2
  obtain ⟨_,hr⟩ := rk_std h.std.1 h.std.2
  let V := (valuation M).v r
  let B := t2B V (valuation M) K
  let S := (valuation M).v (r+L)
  let W := t2W1 (M.take (r+L)) V (valuation (M.take (r+L))) r
  have hf : sh V (succ V) B = B :=
    t_sigmaB hX hJ (consistent h.std.1 h.std.2) hg hr hp hx h.heights.2 hh h.heights.1
      (fun i he => (hu i he).elim) hk
  obtain ⟨hB,hb',ho⟩ := original h hg hk
  obtain ⟨hw,hw'⟩ := initial h hg ht hk hf
  have hs := sub h hg
  have hks (i : Nat) : addN V i < S := by unfold S;rw [hs];exact app_natT_lt_add_w V i
  have hv := hg.ot_v _ (Local.source h).size
  have hx' := hg.ot_o _ (Local.source h).size
  rw [ho] at hx'
  have hot (n : Nat) : isOT (psi V (seqS V B W n) z) = true := by
    have he := (hn n).ot_o _ (Local.recut h (by omega : 2 ≤ n+2)).size
    rw [form h hg hp hu hn ht hk n] at he
    exact he
  have h₁ := seqS_lb hv hb' hf hB hks hw hot k
  have h₂ := upper hv hb' hs hf hB (isOT_arg hx') hw (lt_of_le_of_lt hw'
    (lt_app_of (by simp))) hot k
  dsimp only
  rw [ho,form h hg hp hu hn ht hk k]
  exact ⟨fsD_base_lt hs h₁,psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h₂⟩)⟩

include ht hn in
theorem comparison (k : Nat) : Local.Comparison M r k 0 := by
  unfold Local.Comparison
  rw [Nat.zero_add]
  have hu' := bounds h hg hp hu hn ht (k+1)
  exact ⟨hu'.1.le,hu'.2.le⟩

#print axioms bounds
#print axioms comparison
end CountedRoot
end Ytosk.Inverse.ThirdRow
