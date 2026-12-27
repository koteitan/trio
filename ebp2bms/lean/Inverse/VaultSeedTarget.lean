import Inverse.VaultSeedComplete

/-! # The last bump adds exactly one to the exponent of the middle column -/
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



theorem rows :
    q ∈ children M r ∧ entry M 1 r < entry M 1 q ∧ entry M 2 q = 1 ∧ entry M 2 r = 0 := by
  obtain ⟨hq,hb,_⟩ := h.indirect hp hne
  have ht := h.len
  have hq' := par_lt _ _ _ _ hp
  have hm : r+L ∈ children M q := mem_children_iff.mpr ⟨by omega,hp⟩
  obtain ⟨hr,hl⟩ := par2_facts h.inv.z2 (by omega : r+L < M.length) h.par
  rw [e1_of_col hb] at hl
  exact ⟨mem_children_iff.mpr ⟨by omega,hq⟩,hl,h.inv.bumpE2 _ _ hm hb,hr⟩

include hg in
theorem value_q :
    isOT (exponent M r L q) = true ∧
    (valuation M).v q = target ((valuation M).v r) (exponent M r L q) := by
  obtain ⟨hq,h₁,h₂,_⟩ := rows h hp hne
  have hi := h.len
  have hm := (mem_children hq).2
  have hj : r+L ∈ children M q := mem_children_iff.mpr ⟨by omega,hp⟩
  have he := split_last_max _ _ (children_sorted M q) hj
    (fun d hd => by have := (mem_children hd).2;omega)
  have hb : bumpTerm M (valuation M) q (r+L) = one := by
    rw [bumpTerm,if_pos (h.indirect hp hne).2.1,children_last (by omega)];rfl
  have hv := (consistent h.std.1 h.std.2 q hm).2
  rw [vRhs,if_neg (by omega),if_neg (by omega),par1_of_child (mem_children_iff.mp hq).2 h₁,
    he,List.map_append,List.map_singleton,hb] at hv
  let G := exponent M r L q
  have ho : isOT G = true := by
    apply isOT_sumN
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · rfl
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp ht
    exact isOT_bumpTerm hg _ _
  have ha := isOT_add ho (show isOT one = true by rfl)
  simp only [sumN,List.foldl_cons,List.foldl_append,List.foldl_nil] at hv
  change (valuation M).v q = sf (add ((valuation M).v r) (omega (sf (add G one)))) at hv
  rw [sf_ot ha,sf_ot (isOT_add (hg.ot_v _ (Local.source h).size) (isOT_omega ha)),
    add_one_eq_succ ho] at hv
  exact ⟨ho,hv⟩

#print axioms value_q

end Indirect
end Ytosk.Inverse.ThirdRow

