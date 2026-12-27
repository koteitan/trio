import Inverse.VaultWalkCriterion

/-! # The first copy also reads the root of the shorter matrix -/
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


omit hp hne in
include hg in
theorem initial_copy (gt : Good3 (expand M 1) (valuation (expand M 1))) :
    (valuation (expand M 2)).o (r+L) =
      psi ((valuation (expand M 2)).v (r+L))
        (sh ((valuation (expand M 1)).v r) ((valuation (expand M 2)).v (r+L))
          (input (expand M 1) r)) z := by
  obtain ⟨rk,hrk⟩ := rk_std h.std.1 h.std.2
  have I := Thin.basic h.std hg hrk
  have hCR := Thin.Proved.Ytosk.V3Main.t2CopyResV3 h.std.1 h.std.2 I h.nz h.last_row r L h.len h.par
  have hs := h.standard_step 2
  have hs' := h.standard_step 1
  have hc := consistent hs.1 hs.2
  have ht := consistent hs'.1 hs'.2
  obtain ⟨_,hr⟩ := rk_std hs'.1 hs'.2
  have hp' := (sInvXJ_std hs'.1 hs'.2).1.toSInv.bumpE2
  have hl : r < (expand M 1).length := by rw [h.length];have := h.pos;omega
  have hn := (h.cut (n:=2) le_rfl).size
  have hx := ((par2_iff M (by have := h.len;omega : r+L < M.length)).mp h.par).2.2.2.2.1
  have hd : 0 < entry M 0 (r+L) - entry M 0 r := by
    have := anc0_e0_lt h.anc (par_lt _ _ _ _ h.par).ne;omega
  have hd' := (Nat.add_sub_of_le (anc0_e0_lt h.anc (par_lt _ _ _ _ h.par).ne).le).symm
  have he : 0 < entry M 1 (r+L) - entry M 1 r := by have := par1_entry_lt h.one;omega
  rw [h.gexp 2] at hc hn ⊢
  rw [h.gexp 1] at ht hr hp' hl gt ⊢
  obtain ⟨hkv,hb,hv,hvv⟩ := hCR 2 le_rfl _ _ hc ht gt
  have hK := t2GuardKids_gexp h.len h.pos h.anc hd' (le_refl 2) hd he hx h.heights.1 hp'
  have hR := t2RootKids_gexp h.len h.pos h.anc hd' (le_refl 2) hd he hx h.heights.1 I.r0p I.sd
  have hf := copy_facts_gexp h.len h.pos h.anc hd' (le_refl 2) hd he hx h.heights.1 hp'
    hc ht gt hr hK hkv hR hb hv hvv
  exact o_copy_root hc ht gt hf hl hn hv hvv rfl

#print axioms initial_copy

end Indirect
end Ytosk.Inverse.ThirdRow

