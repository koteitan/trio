import Inverse.VaultSeedCeiling

/-! # Bounds on the second expansion from the prefix alone -/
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



include hg in
theorem pair (hnc : ¬ Counted M r q)
    (gt : Good3 (expand M 1) (valuation (expand M 1)))
    (gp : Good3 (lower M) (valuation (lower M)))
    (gn : Good3 (expand M 2) (valuation (expand M 2)))
    (hb : start M r q ≠ z) :
    let B := start M r q
    let Y := input (expand M 2) r
    let V := (valuation M).v r
    let S := qnS M (valuation M) r L q
    isOT B = true ∧ (Y ≤ sh V S B ∨ ∃ u, Y = app B u) := by
  have hn := le_refl 2
  obtain ⟨hl,hh⟩ := prefix_le h hp hne hnc gt gp
  have hs := h.standard_step 2
  have hc := consistent hs.1 hs.2
  have hcut := (h.cut hn).size
  have hq := lt_trans (par_lt _ _ _ _ hp) hcut
  have ht := h.standard_step 1
  have hr : r < (expand M 1).length := by rw [h.length];have := h.pos;omega
  have hz := gt.ot_o r hr
  rw [o_cl_eq (consistent ht.1 ht.2) gt hr] at hz
  obtain ⟨_,hvq,hvp⟩ := levels h hp hne hg hn gn
  have hu := initial_copy h hg gt
  rw [hvp] at hu
  let V := (valuation M).v r
  let S := qnS M (valuation M) r L q
  let Z := input (expand M 1) r
  have hu' : (valuation (expand M 2)).o (r+L) = psi S (sh V S Z) z := by
    rcases hh with he|he
    · rw [hu,he,sh_z];unfold Z;rw [he,sh_z]
    rw [hu,he]
  have ho := gn.ot_o _ hcut
  rw [hu'] at ho
  obtain ⟨hcl,hd⟩ := cl_vals hc gn hq
  have he := o_last_form (Lc:=[]) hc hq (gn.ot_v _ hq) (layout h hp hne hn).2.1
    (fun c hh => hcl _ (List.mem_map_of_mem hh)) hd hu'
  rw [hvq] at he
  let W := step S z S (sh V S Z) z
  have he' : (valuation (expand M 2)).o q = psi S W z := he
  have hw := gn.ot_o _ hq
  rw [he'] at hw
  have hi : r < (expand M 2).length := by omega
  obtain ⟨hj,hd'⟩ := cl_vals hc gn hi
  rw [(layout h hp hne hn).1] at hj hd'
  have hB : start M r q = t2B V (valuation (expand M 2)) (prior M r q) := by
    have hm : (prior M r q).map (valuation (expand M 2)).o =
        (prior M r q).map (valuation (lower M)).o :=
      List.map_congr_left fun _ hi => earlier h hp hne hn hi
    unfold start t2B
    rw [hm]
  have hge := (Extension.append_step (v:=V) (ρ:=valuation (expand M 2))
    (fun _ hm => hj _ (List.mem_map_of_mem hm)) hd' he').2
  rw [← hB] at hge
  have hbo : isOT (start M r q) = true := by
    rw [hB]
    apply isOT_spArg _ _ _ rfl
    apply isOT_sumN
    intro t hm
    apply (hj t _).1
    rw [List.map_append]
    exact List.mem_append_left _ hm
  refine ⟨hbo,?_⟩
  dsimp only
  rw [frame h hp hne hg hn gn he']
  exact (ceiling_pair (hg.ot_v _ (Local.source h).size) (isOT_sub hw) (qnS_gt ..)
    hb hbo (isOT_arg hz) hl ho rfl hw hge).imp_right fun heq => ⟨_,heq⟩

#print axioms pair

end Indirect
end Ytosk.Inverse.ThirdRow

