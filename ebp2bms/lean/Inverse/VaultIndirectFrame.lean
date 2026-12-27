import Inverse.VaultIndirectLevels
import Ytosk.V3PSeedOG

/-! # Every expanded root ends with a contribution at the new level -/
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


def start (M : Mat) (r q : Nat) : T :=
  t2B ((valuation M).v r) (valuation (lower M)) (prior M r q)

def input (N : Mat) (r : Nat) :=
  t2B ((valuation N).v r) (valuation N) (CL N r)

omit h hp hne in
theorem high {K : List Nat} (hs : standard N) (gn : Good3 N (valuation N))
    (hi : i < N.length) (hcl : CL N i = K ++ [j]) (hj : (valuation N).o j = psi s y z) :
    AllGeT (psi s z z) (input N i) := by
  obtain ⟨hs',hd⟩ := cl_vals (consistent hs.1 hs.2) gn hi
  have hh := sumN_dec _ hs' hd
  have hm : psi s z z ≤ (valuation N).o j := by
    rw [hj]
    rcases (z_le y).eq_or_lt with he|he
    · rw [← he]
    exact le_of_lt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,he⟩))
  have hc : ∀ t ∈ summands (sumN ((CL N i).map (valuation N).o)), psi s z z ≤ t := by
    rw [hh.2,hcl,List.map_append,List.map_singleton]
    rw [hcl,List.map_append,List.map_singleton] at hd
    intro t ht
    rcases List.mem_append.mp ht with ht|ht
    · exact le_trans hm ((List.pairwise_append.mp hd).2.2 t ht _ (by simp))
    rw [List.mem_singleton.mp ht];exact hm
  intro t ht
  exact (spArg_summands_ge (a:=(valuation N).v i) ⟨s,z,rfl⟩ _ z hh.1 hc
    (by simp [summands]) t ht).not_gt

include hg hn in
theorem frame (gn : Good3 (expand M n) (valuation (expand M n)))
    (he : (valuation (expand M n)).o q = psi (qnS M (valuation M) r L q) y z) :
    let V := (valuation M).v r
    input (expand M n) r = step V (start M r q) (qnS M (valuation M) r L q) y z := by
  have hs := h.standard_step n
  have hc := consistent hs.1 hs.2
  have hr : r < (expand M n).length := by have := (h.cut hn).size;omega
  obtain ⟨hs',hd⟩ := cl_vals hc gn hr
  have hcl := (layout h hp hne hn).1
  have ho := o_last_form hc hr (gn.ot_v _ hr) hcl (fun c hh => hs' _ (List.mem_map_of_mem hh)) hd he
  have hm : (prior M r q).map (valuation (expand M n)).o =
      (prior M r q).map (valuation (lower M)).o :=
    List.map_congr_left fun _ hi => earlier h hp hne hn hi
  rw [o_cl_eq hc gn hr,hm] at ho
  have hv := (levels h hp hne hg hn gn).1
  unfold input start t2B
  dsimp only
  rw [hv] at ho ⊢
  exact (T.psi.inj ho).2.1

include hg hn in
theorem argument (gn : Good3 (expand M n) (valuation (expand M n))) :
    let N := expand M n
    let X := input N r
    let S := qnS M (valuation M) r L q
    (valuation N).o r = psi ((valuation M).v r) X z ∧
    isOT X = true ∧ start M r q < X ∧ AllGeT (psi S z z) X := by
  have hs := h.standard_step n
  have hc := consistent hs.1 hs.2
  have hl := (h.cut hn).size
  have hr : r < (expand M n).length := by omega
  have hq : q < (expand M n).length := lt_trans (par_lt _ _ _ _ hp) hl
  obtain ⟨hv,hvq,_⟩ := levels h hp hne hg hn gn
  obtain ⟨y,he⟩ := o_psi_sub hc hq
  rw [sf_ot (gn.ot_v _ hq),hvq] at he
  have ho : (valuation (expand M n)).o r = psi ((valuation M).v r) (input (expand M n) r) z :=
    by rw [← hv]; exact o_cl_eq hc gn hr
  have hot := gn.ot_o _ hr
  rw [ho] at hot
  refine ⟨ho,isOT_arg hot,?_,high hs gn hr (layout h hp hne hn).1 he⟩
  dsimp only
  rw [frame h hp hne hg hn gn he]
  exact lt_step (by rw [← he];exact gn.ot_o _ hq) z

#print axioms argument
end Indirect
end Ytosk.Inverse.ThirdRow
