import Inverse.VaultLowerRows

/-! # The argument at the copy root in row two is always a limit under Good3 -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}


namespace Local
open ALbE LB
variable (h : Case M r L)
include h

theorem limit (hg : Good3 M (valuation M)) :
    limitArg ((valuation M).o r) = true := by
  have hl := h.len
  have hi := (source h).size
  have I := h.inv
  have hc := consistent h.std.1 h.std.2
  have hmem : r+1 ∈ CL M r := List.mem_filter.mpr
    ⟨(first_child h).1,decide_eq_true (first_child h).2⟩
  obtain he|⟨K,j,hj⟩ := AT0.nil_or_snoc (CL M r)
  · rw [he] at hmem;contradiction
  have ht := cl_mem_children (show j ∈ CL M r by simp [hj])
  have hm := (mem_children ht).2
  have hv := e1_child_r hl I.r0p I.sibDec h.one ht
  have hn := v_ne_z_of_e1 hc hm (by omega)
  obtain ⟨b,hb⟩ := o_psi_sub hc hm
  rw [sf_ot (hg.ot_v _ hm)] at hb
  have hh := hg.ot_o _ hm
  rw [hb] at hh
  have hx := o_last_form hc hi (hg.ot_v _ hi) hj
    (fun _ hu => single_o hc hg (mem_children (cl_mem_children hu)).2)
    (cl_vals hc hg hi).2 hb
  rw [hx,limitArg,Bool.not_eq_true']
  cases hs : isSucc b with
  | false => exact step_not_succ hh hs (fun he => hn (psi.inj he).1)
  | true =>
    rw [← init_app_one hs] at hh ⊢
    exact step_not_succ_succ hh

def Comparison (M : Mat) (r k s : Nat) : Prop :=
  let x := (valuation M).o r
  let y := (valuation (expand M (s+k+3))).o r
  fsD x (natT (k+1)) ≤ y ∧ y ≤ x

theorem sandwich {s : Nat} (ha : Atomic M) (hg : Good3 M (valuation M))
    (hn : Truncation.Outputs (expand M (s+k+3))) (hc : Comparison M r k s) :
    Vault.Sweep.Band M (k+1) (s+k+3) := by
  apply band h ha
  simp only [test,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  refine ⟨⟨⟨⟨?_,limit h hg⟩,?_⟩,hc.1⟩,hc.2⟩
  · simp only [Horizontal.good,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
    exact fun i hi => ⟨⟨hg.ot_o i hi,hg.ot_v i hi⟩,hg.dec i hi⟩
  have hs := h.standard_step (s+k+3)
  have hl := (recut h (by omega : 2 ≤ s+k+3)).size
  obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
  intro i hi
  exact ⟨hn _ (by omega),ot_v_of_o (consistent hs.1 hs.2) hr hn i (by omega)⟩

#print axioms limit
#print axioms sandwich
end Local
end Ytosk.Inverse.ThirdRow

