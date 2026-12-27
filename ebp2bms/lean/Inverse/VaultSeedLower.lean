import Inverse.VaultSeedFork

/-! # Subscripts of both parents at the shortened second expansion -/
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



theorem lowered (good : ∀ P, standard P → Good3 P (valuation P))
    (hnc : ¬ Counted M r q) :
    Fork M (lower M) (r+L) r q ∧ (valuation (lower M)).v r = (valuation M).v r ∧
    (valuation (lower M)).v q = level ((valuation M).v r) (exponent M r L q) := by
  have hn := le_refl 2
  have b := h.cut hn
  have hl := b.size
  have hq := par_lt _ _ _ _ hp
  obtain ⟨_,_,hpq,hqr,_⟩ := layout h hp hne hn
  obtain ⟨hv,hvq,_⟩ := levels h hp hne (good _ h.std) hn (good _ b.std)
  have he := (short h hp hne hnc).2.1
  rw [h.one_step] at he
  have hu : Fork M (lower M) (r+L) r q := by
    have ht := good _ (Sibling.take (i:=r+L) h.std)
    refine ⟨⟨h.std,h.len,ht⟩,⟨Sibling.take b.std,?_,by rwa [he]⟩,he,hp,?_,(h.indirect hp hne).1,?_⟩
    · rw [lower,List.length_take,← h.len];omega
    · rw [lower,par_take _ _ _ (by have := h.len;omega),hpq]
    rw [lower,par_take _ _ _ (by have := h.len;omega),hqr]
  refine ⟨hu,?_⟩
  let P := (expand M 2).take (r+L+1)
  have hp' : par P 0 (r+L) = some q := by unfold P;rw [par_take _ _ _ (by omega),hpq]
  have h₁ : par P 1 (r+L) = some r := by unfold P;rw [par_take _ _ _ (by omega),h.parent hn]
  have a := anc0_of_par P 1 r (r+L) h₁
  have c : Pivot.Case P r L (entry P 0 (r+L) - entry P 0 r) :=
    ⟨Sibling.take b.std,by unfold P;rw [List.length_take,Nat.min_eq_left hl],h.pos,
      (Nat.add_sub_of_le (anc0_e0_lt a (par_lt _ _ _ _ h.par).ne).le).symm,h₁,
      by unfold P;rw [entry_take _ _ (by omega),b.zero]⟩
  have I := c.inv
  rw [← h.first hn]
  exact ⟨(Pivot.Local.frozen c b.partial_read).symm.trans hv,
    ((Pivot.Local.unaffected c b.partial_read hq).2
      (nodep_v_q c.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab c.zero hp')).trans hvq⟩

#print axioms lowered

end Indirect
end Ytosk.Inverse.ThirdRow

