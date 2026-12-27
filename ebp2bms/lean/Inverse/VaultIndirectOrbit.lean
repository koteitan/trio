import Inverse.VaultIndirectFrame

/-! # A single shift describes every indirect expansion from the second onward -/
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


omit h hp hne in
theorem reduce {V B S X : T} (hv : isOT V = true) (hs : isOT S = true)
    (hvs : V < S) (hx : isOT X = true) (hb : B < X) (hh : AllGeT (psi S z z) X) :
    step V B S (step S z S (sh V S X) z) z = sh V S X := by
  have he := H_of_high hs (G.allGe_sh hv hs hvs hx hh)
  have hu := lt_of_lt_of_le hb (le_sh hv hs hvs.le hx)
  have hz := lt_of_le_of_lt (z_le B) hu
  have hi : step S z S (sh V S X) z = sh V S X := by
    unfold step
    rw [if_pos ⟨hz,psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hz⟩)⟩,he]
  rw [hi]
  unfold step
  rw [if_pos ⟨hu,psi_lt_psi_z_iff.mpr (.inl hvs)⟩,he]

include hg hn in
theorem next (gn : Good3 (expand M n) (valuation (expand M n)))
    (gn' : Good3 (expand M (n+1)) (valuation (expand M (n+1)))) :
    input (expand M (n+1)) r =
      sh ((valuation M).v r) (qnS M (valuation M) r L q) (input (expand M n) r) := by
  have hn' : 2 ≤ n+1 := by omega
  have hs := h.standard_step (n+1)
  have hc := consistent hs.1 hs.2
  have hl := (h.cut hn').size
  have hq := lt_trans (par_lt _ _ _ _ hp) hl
  have hcl := (layout h hp hne hn').2.1
  obtain ⟨hv,_,ht⟩ := levels h hp hne hg hn gn
  obtain ⟨_,hvq,_⟩ := levels h hp hne hg hn' gn'
  obtain ⟨ho,hx,hb,hh⟩ := argument h hp hne hg hn gn
  have hu := (h.copied hn gn).1
  unfold transport at hu
  dsimp only at hu
  rw [← (h.common hn).2,← (h.common hn).1,hv,ht,ho,shO,shf_self,sh_z] at hu
  obtain ⟨hs',hd⟩ := cl_vals hc gn' hq
  have he := o_last_form (Lc:=[]) hc hq (gn'.ot_v _ hq) hcl
    (fun c hh => hs' _ (List.mem_map_of_mem hh)) hd hu
  rw [hvq] at he
  rw [frame h hp hne hg hn' gn' he]
  exact reduce (hg.ot_v _ (Local.source h).size) (by rw [← hvq];exact gn'.ot_v _ hq)
    (qnS_gt ..) hx hb hh

include hg in
theorem orbit (gn : ∀ j, Good3 (expand M (j+2)) (valuation (expand M (j+2)))) (m : Nat) :
    let V := (valuation M).v r
    let S := qnS M (valuation M) r L q
    let X := input (expand M 2) r
    (valuation (expand M (m+2))).o r = psi V (shIt V S X m) z := by
  have he : input (expand M (m+2)) r =
      shIt ((valuation M).v r) (qnS M (valuation M) r L q) (input (expand M 2) r) m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show m+1+2 = m+2+1 by omega,next h hp hne hg (by omega) (gn m) (gn (m+1)),ih,shIt]
  exact ((argument h hp hne hg (by omega) (gn m)).1).trans (by rw [he])

#print axioms next
#print axioms orbit
end Indirect
end Ytosk.Inverse.ThirdRow
