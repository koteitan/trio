import Inverse.VaultSeedTower

/-! # A high leaf under a bump points to the next sibling -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Indirect
open Extension Extension.Walk V3Main.SeedPF ACpF

theorem Link.forward (X : SInvX M) (h : Link M r d j) :
    d < j ∧ topped M d = true ∧ ∃ b k, b ∈ children M d ∧ col M b = bump M d ∧
      k ∈ children M b ∧ entry M 1 d ≤ entry M 1 k ∧ upg M k = some j ∧ j = k+1 := by
  obtain ⟨hd,_,hj,b,k,hb,he,hk,hh,hu⟩ := h
  have hdk := (mem_children hb).1.trans (mem_children hk).1
  have ha := (anc0_of_child hb).trans (anc0_of_child hk)
  have hkj : j = k+1 := by
    by_contra hn
    have he' := ((upg_facts hu).choose_spec.2.2.2).resolve_left hn
    have hdj : d = j := by
      rcases le_total d j with hl|hl
      · by_contra h
        exact (mem_children hd).1.not_ge (anc0_par (anc_between ha j hl he'.2.le) h
          (mem_children_iff.mp hj).2).le
      by_contra h
      exact (mem_children hj).1.not_ge (anc0_par (anc_between he'.1 d hl hdk.le) (Ne.symm h)
        (mem_children_iff.mp hd).2).le
    subst j
    exact X.toSInv.uab _ _ hu hn b hb he (anc0_of_child hk)
  refine ⟨by omega,?_,b,k,hb,he,hk,hh,hu,hkj⟩
  rw [topped,(X.loc.2.2.2 _ _ _ hb he hk hh).2.2.2]
  simp [he]

theorem Link.copy (X : SInvX M) (h : Link M r d j) (he : N.take p = M.take p)
    (hj : j < p) : Link N r d j := by
  obtain ⟨hd,_,b,k,hb,hc,hk,hh,hu,hkj⟩ := h.forward X
  have hl := (mem_children h.child).1
  have h₁ := (mem_children hb).1
  have h₂ := (mem_children hk).1
  have ht {i e : Nat} (hm : e ∈ children M i) (hl : e < p) : e ∈ children N i := by
    have hh : e ∈ children (M.take p) i := by rw [children_take];simp [hm,hl]
    rw [← he,children_take] at hh
    exact (List.mem_filter.mp hh).1
  have hf (e) (hl : e < p) : entry N 1 e = entry M 1 e := by
    rw [← entry_take N 1 hl,he,entry_take M 1 hl]
  refine ⟨ht h.child (by omega),?_,ht h.after hj,b,k,ht hb (by omega),?_,ht hk (by omega),?_,?_⟩
  · rw [hf r (by omega),hf d (by omega)];exact h.above
  · rw [← col_take N (by omega : b < p),← bump_take N (by omega : d < p),he,
      col_take _ (by omega),bump_take _ (by omega),hc]
  · rwa [hf d (by omega),hf k (by omega)]
  rw [← upg_take N (by omega : k+1 < p),he,upg_take M (by omega),hu]

#print axioms Link.copy

end Indirect
end Ytosk.Inverse.ThirdRow

