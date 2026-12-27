import Inverse.VaultOrderPrefix

/-! # The old left sibling needs no separate lower bound -/
namespace Ytosk.Inverse.OrderProof
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

variable (good : Regular)

structure Adj (M : Mat) (m i j : Nat) : Prop where
  left : i ∈ children M m
  right : j ∈ children M m
  lt : i < j
  next : ∀ e ∈ children M m, i < e → j ≤ e
  eq : col M i = col M j
  rise : entry M 1 m < entry M 1 j
  two : entry M 2 j = 1

theorem Adj.order (h : Adj M m i j) (ht : Twins M ρ) : ρ.v j ≤ ρ.v i :=
  ht _ _ _ h.left h.right h.lt h.next h.eq h.rise h.two

theorem Adj.move (h : Adj N m i j) (he : N.take p = M.take p) (hj : j < p) : Adj M m i j := by
  have mem (c) (hc : c < p) : c ∈ children M m ↔ c ∈ children N m := by
    have hh := congrArg (fun A => children A m) he
    dsimp only at hh
    rw [children_take,children_take] at hh
    simpa [hc] using (show c ∈ _ ↔ c ∈ _ from Iff.of_eq (congrArg (fun l => c ∈ l) hh.symm))
  have hc (c) (h : c < p) : col M c = col N c := by rw [← col_take M h,← he,col_take N h]
  have hi := h.lt.trans hj
  have hm := (mem_children h.right).1.trans hj
  refine ⟨(mem i hi).mpr h.left,(mem j hj).mpr h.right,h.lt,?_,?_,?_,?_⟩
  · intro e he' hl
    by_cases h' : e < p
    · exact h.next e ((mem e h').mp he') hl
    omega
  · rw [hc _ hi,hc _ hj,h.eq]
  · rw [e1_of_col (hc _ hm),e1_of_col (hc _ hj)];exact h.rise
  rw [e2_of_col (hc _ hj)];exact h.two

include good in
theorem earlier (hs : standard M) (hn : standard N) (hl : p+1=M.length)
    (he : N.take p = M.take p) (ht : Twins M (valuation M))
    (ha : Adj N m i j) (hj : j < p) (hu : (valuation N).v j ≤ (valuation M).v j) :
    (valuation N).v j ≤ (valuation N).v i := by
  have hm := ha.move he hj
  have hs' := Sibling.take (i:=p) hs
  obtain ⟨rk,hr⟩ := rk_std hs'.1 hs'.2
  rcases loc_or_infl_drop hl hs.1 hs.2 (consistent hs.1 hs.2) (good _ hs)
      (consistent hs'.1 hs'.2) hr hm.left hm.right hm.lt hm.next hj with hv|⟨hx,hb⟩
  · have hle : p ≤ N.length := by
      have := congrArg List.length he
      simp only [List.length_take] at this;omega
    have hh := take_sub good hn (ha.lt.trans hj) hle
    rw [he,hv] at hh
    exact hu.trans ((hm.order ht).trans hh)
  have hu' : upg N (j-1) = some j := by
    have h' : j-1+1 < p := by have := ha.lt;omega
    rw [← upg_take _ h',he,upg_take _ h',hx]
  rw [← he,topped_take_of_sib ha.left ha.right ha.lt hj.le] at hb
  obtain ⟨h₁,h₂,hz,b,hm',hb',hk⟩ := upg_leaf_under_bump (sInvXJ_std hn.1 hn.2).1
    ha.left ha.right ha.lt ha.next ha.eq hu' hb
  exact (v_lt_of_upg_under_bump (consistent hn.1 hn.2) (good _ hn) h₁ h₂ hm' hb' hk hz hu').le

#print axioms earlier

end Ytosk.Inverse.OrderProof

