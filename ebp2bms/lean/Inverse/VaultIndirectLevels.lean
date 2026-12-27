import Inverse.VaultIndirectLayout

/-! # The common initial sum and all three subscripts in the indirect case -/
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


include hn in
theorem earlier (hi : i ∈ prior M r q) :
    (valuation (expand M n)).o i = (valuation (lower M)).o i := by
  obtain ⟨hcl,_,hpq,hqr,_⟩ := layout h hp hne hn
  have b := h.cut hn
  have hl := b.size
  have hq := par_lt _ _ _ _ hp
  have hr := par_lt _ _ _ _ h.par
  have hiq := of_decide_eq_true (List.mem_filter.mp hi).2
  let P := (expand M n).take (r+L+1)
  have hc : i ∈ children P r := by
    unfold P;rw [b.kids hr]
    apply cl_mem_children
    rw [hcl];exact List.mem_append_left _ hi
  have hp' : par P 0 (r+L) = some q := by unfold P;rw [par_take _ _ _ (by omega),hpq]
  have hq' : par P 0 q = some r := by unfold P;rw [par_take _ _ _ (by omega),hqr]
  have h₁ : par P 1 (r+L) = some r := by unfold P;rw [par_take _ _ _ (by omega),h.parent hn]
  have a := anc0_of_par P 1 r (r+L) h₁
  have c : Pivot.Case P r L (entry P 0 (r+L) - entry P 0 r) :=
    ⟨Sibling.take b.std, by unfold P;rw [List.length_take,Nat.min_eq_left hl],h.pos,
      (Nat.add_sub_of_le (anc0_e0_lt a hr.ne).le).symm,h₁,
      by unfold P;rw [entry_take _ _ (by omega),b.zero]⟩
  have I := c.inv
  rw [← h.first hn]
  symm
  apply (Pivot.Local.unaffected c b.partial_read (by omega : i < r+L)).1
  intro hd
  exact nodep_sib c.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab c.zero hq'
    (Anc0.step hp' (.refl q)) (fun _ =>
      nodep_v_q c.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab c.zero hp')
    _ i (Nat.le_refl _) hc hiq true i hd (.refl i)

include hg hn in
theorem levels (gn : Good3 (expand M n) (valuation (expand M n))) :
    let σ := valuation (expand M n)
    let S := qnS M (valuation M) r L q
    σ.v r = (valuation M).v r ∧ σ.v q = S ∧ σ.v (r+L) = S := by
  have hs := h.standard_step n
  have hc := consistent hs.1 hs.2
  have hl := (h.cut hn).size
  have hr := par_lt _ _ _ _ h.par
  have hpq := (layout h hp hne hn).2.2.2.2
  have he := v_upg_eq hc hl (by have := par1_entry_lt (h.parent hn);omega) (h.cut hn).zero hpq
    (by rw [h.parent hn];exact gn.ot_v r (by omega))
    (fun _ _ _ _ hk => gn.ot_o _ (mem_children hk).2)
  dsimp only
  rw [he]
  refine ⟨?_,and_self_iff.mpr ?_⟩
  · obtain ⟨_,hrk⟩ := rk_std hs.1 hs.2
    obtain ⟨_,_,_,_,hd,he'⟩ := h.delta
    obtain ⟨hq,hb,_⟩ := h.indirect hp hne
    have hqb : ∀ i, par M 0 q = some i → col M q ≠ bump M i := by
      intro i hi heq
      rw [hq] at hi;cases hi
      have hx := par1_entry_lt h.one
      rw [e1_of_col hb] at hx
      exact (lt_irrefl _ (show entry M 1 r < entry M 1 r by
        change entry M 1 r < entry M 1 q at hx
        rw [e1_of_col heq] at hx;exact hx))
    rw [h.step hd he' n] at hs hc hrk ⊢
    exact vr_N h.len h.pos h.anc hp hd hn he' h.heights.1 (par1_entry_lt h.one) hqb h.one
      h.inv.uat (sInvXJ_std hs.1 hs.2).1.toSInv.uat (consistent h.std.1 h.std.2) hc hrk
  · obtain ⟨_,hrk⟩ := rk_std h.std.1 h.std.2
    rw [h.gexp n] at hc ⊢
    exact Thin.Proved.Ytosk.vq_eq_gexp h.std.1 h.std.2 (Thin.basic h.std hg hrk)
      h.nz h.last_row h.len h.par hn hc hp hne

#print axioms earlier
#print axioms levels
end Indirect
end Ytosk.Inverse.ThirdRow
