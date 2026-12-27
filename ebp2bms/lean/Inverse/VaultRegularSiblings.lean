import Inverse.VaultRegularCounted

/-! # Sibling order on prefixes using just the given matrix -/
namespace Ytosk.Inverse.Regularity
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

open Truncation (Outputs)
open Pivot Pivot.Local


namespace LocalOrder
open OrderProof (Adj Below)
variable (good : Terms)


include good in
theorem take_sub (hs : standard M) (hg : Good3 M (valuation M)) (hi : i < p) (hl : p ≤ M.length) :
    (valuation (M.take p)).v i ≤ (valuation M).v i := by
  induction M using List.reverseRecOn with
  | nil => simp at hl;omega
  | append_singleton M x ih =>
    by_cases he : p = (M ++ [x]).length
    · rw [he,List.take_length]
    have ht : (M ++ [x]).take M.length = M := by simp
    have hm := Sibling.take (i:=M.length) hs
    rw [ht] at hm
    simp at hl he
    have hp : p ≤ M.length := by omega
    have hx := (Truncation.erase hs (p:=M.length) (by simp) hg
      (good _ (Sibling.take hs)).ot_o).2 i (hi.trans_le hp)
    rw [ht] at hx
    rw [List.take_append_of_le_length hp]
    have gh := (shorter good hs hg M.length).1
    rw [ht] at gh
    exact (ih hm gh hp).trans hx.2

include good in
theorem earlier (hs : standard M) (hn : standard N) (hg : Good3 M (valuation M)) (gn : Good3 N (valuation N))
    (hl : p+1=M.length)
    (he : N.take p = M.take p) (ht : Twins M (valuation M))
    (ha : Adj N m i j) (hj : j < p) (hu : (valuation N).v j ≤ (valuation M).v j) :
    (valuation N).v j ≤ (valuation N).v i := by
  have hm := ha.move he hj
  have hs' := Sibling.take (i:=p) hs
  obtain ⟨rk,hr⟩ := rk_std hs'.1 hs'.2
  rcases loc_or_infl_drop hl hs.1 hs.2 (consistent hs.1 hs.2) hg
      (consistent hs'.1 hs'.2) hr hm.left hm.right hm.lt hm.next hj with hv|⟨hx,hb⟩
  · have hle : p ≤ N.length := by
      have := congrArg List.length he
      simp only [List.length_take] at this;omega
    have hh := take_sub good hn gn (ha.lt.trans hj) hle
    rw [he,hv] at hh
    exact hu.trans ((hm.order ht).trans hh)
  have hu' : upg N (j-1) = some j := by
    have h' : j-1+1 < p := by have := ha.lt;omega
    rw [← upg_take _ h',he,upg_take _ h',hx]
  rw [← he,topped_take_of_sib ha.left ha.right ha.lt hj.le] at hb
  obtain ⟨h₁,h₂,hz,b,hm',hb',hk⟩ := upg_leaf_under_bump (sInvXJ_std hn.1 hn.2).1
    ha.left ha.right ha.lt ha.next ha.eq hu' hb
  exact (v_lt_of_upg_under_bump (consistent hn.1 hn.2) gn h₁ h₂ hm' hb' hk hz hu').le

theorem whole (hs : standard M) (hg : Good3 M (valuation M)) (ht : Twins M (valuation M)) : SibColW M (valuation M) := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  apply sibColW_of_U X (consistent hs.1 hs.2) hg
  intro p i j hi hj hij hnext he hb hn
  have h₂ := e2_ne_zero_of_not_counted he hb hn
  have h₁ := J j p h₂ (mem_children_iff.mp hj).2
  have he' : entry M 2 j = 1 := by have := X.z2 j;omega
  apply ht p i j hi hj hij hnext he _ he'
  refine lt_of_le_of_ne h₁ ?_
  intro h
  apply hb
  rw [he,col_eq_entries,bump,X.r0p _ _ (mem_children_iff.mp hj).2,h,he']

include good in
theorem shorten (hs : standard M) (hg : Good3 M (valuation M)) (ht : Twins M (valuation M)) (p : Nat) :
    Twins (M.take p) (valuation (M.take p)) := by
  induction M using List.reverseRecOn with
  | nil => simp;exact ht
  | append_singleton M x ih =>
    by_cases hl : (M ++ [x]).length ≤ p
    · rwa [List.take_of_length_le hl]
    have he : (M ++ [x]).take M.length = M := by simp
    have hm := Sibling.take (i:=M.length) hs
    rw [he] at hm
    rw [List.take_append_of_le_length (by simp at hl;omega)]
    have gn := (shorter good hs hg M.length).1
    rw [he] at gn
    apply ih hm gn
    intro m i j hi hj hij hnext heq h₁ h₂
    have hj' := (mem_children hj).2
    apply earlier good hs hm hg gn (by simp) (by simp) ht ⟨hi,hj,hij,hnext,heq,h₁,h₂⟩ hj'
    have hh := take_sub good hs hg hj' (by simp)
    rwa [he] at hh

#print axioms whole
#print axioms shorten

end LocalOrder

end Ytosk.Inverse.Regularity

