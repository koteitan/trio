import Inverse.VaultSeedFrozen

/-! # All shift hypotheses for a repeated counted path -/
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



open Extension Extension.Walk
theorem setup (good : ∀ P, standard P → Good3 P (valuation P))
    (ht : Twins M (valuation M)) (hnc : ¬ Counted M r q) (hf : Front M r q d) :
    ∃ rk, Context M (lower M) (r+L) r q d (exponent M r L q) rk := by
  have hs := h.std
  have hg := good _ hs
  obtain ⟨H,_,hvq⟩ := lowered h hp hne good hnc
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  obtain ⟨rk,R⟩ := rk_std hs.1 hs.2
  obtain ⟨hq,h₁,h₂,hr⟩ := rows h hp hne
  obtain ⟨hpq,hb,_⟩ := h.indirect hp hne
  have hm := (mem_children hq).2
  have hv := hg.ot_v _ (Local.source h).size
  have hc := consistent hs.1 hs.2
  have hlt := Thin.Proved.Ytosk.qn_vqlt hs.1 hs.2 (Thin.basic hs hg R) h.len h.par hp hne
  obtain ⟨ho,hmq⟩ := value_q h hp hne hg
  have hvs := qnS_gt M (valuation M) r L q
  have hh (j) (hj : j ∈ children M r) (hl : j < q) :=
    hlt.trans_le (twins_le X ht hj hq hl h₁ h₂)
  have hl := qn_omega_lev X J hc hg R (by have := h.len;omega) h.par hp hpq hb
  refine ⟨rk,H,hf,hg,good _ H.right.std,
    ⟨hc,R,(Local.source h).size,fun _ h _ => hg.ot_v _ h,fun _ h _ => hg.ot_o _ h⟩,
    hq,(Gate.uncounted h hq hnc).2,hmq,hvq,hvs,hlt.trans_eq hmq,hh,ho,hl,?_,
    fixes h hp hne hg ht hnc⟩
  have hs' := Thin.Proved.Ytosk.qnS_ot (Thin.basic hs hg R) (Local.source h).size L q
  have hu : shf ((valuation M).v r) (qnS M (valuation M) r L q) ((valuation M).v q) =
      (valuation M).v q := by
    rw [hmq];exact fixed hv ho hl
  intro i hi
  have ha := tg_main X J hc hg R hpq hm h₂ h₁ hr hs' hvs
    (fun _ _ h => add_omega_absorb h) (fun d h j _ => hh d h j)
    (fun _ _ _ => hu)
  exact ⟨(ha _ i hi.1 hi.2).1 le_rfl,(ha _ i hi.1 hi.2).2 le_rfl⟩

#print axioms setup

end Indirect
end Ytosk.Inverse.ThirdRow

