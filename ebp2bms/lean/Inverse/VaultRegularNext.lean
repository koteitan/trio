import Inverse.VaultRegularInherit

/-! # Local simultaneous propagation of sibling order through all three rows -/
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
include good

theorem firstRow (h : Horizontal.Case M r L) (k : Nat)
    (gn : Good3 (expand M (k+3)) (valuation (expand M (k+3)))) : Below M (k+3) := by
  open Horizontal Horizontal.Local in
    intro i hi
    have hx := h.len
    have hn' : 2 ≤ k+3 := by omega
    rw [h.step]
    rw [h.step] at gn
    have hn := gn
    have hu := upper h k hn (Truncation.drop h.std h.len h.good (good _ (Sibling.take h.std)).ot_o r)
    have ht : i < (copies M r L (k+3)).length := by
      rw [h.length]
      have := Nat.mul_le_mul_right L hn'
      omega
    have hv := (h.values hn' i ht).2
    by_cases hir : i < r
    · by_cases hd : DepX M (r+L) false i
      · exact (((calls h (k+1) hn hu i hir).2 hd).bounds).2.2.2.1
      exact ((hv (fun he => hd he.2)).trans (tau_v_lt hir)).le
    exact ((hv (fun he => by omega)).trans (tau_v_x hn' (by omega))).le

theorem secondRow (h : Pivot.Case M r L d) (hg : Good3 M (valuation M)) (k : Nat) : Below M (k+3) := by
  open Pivot.Local in
    intro i hi
    have hl := h.len
    have hi' : i < r+L := by omega
    have hs := partial_step h (by omega : 2 ≤ k+3)
    by_cases hd : DepX M (r+L) false i
    · have hv : Check M r L k := by
        have ht := initial_zero h hg (good _ (Sibling.take h.std)).ot_o
        rw [← Nat.zero_add k]
        apply check h hg ht
        intro t _
        apply valid_of_outputs h
        apply (good _ _).ot_o
        rw [h.step];exact h.standard_step _
      exact ((engine h hg hs hv.1 (seed_form h hg k) hv.2 i hi').2 hd).bounds.2.2.2.1
    exact ((unaffected h hs hi').2 hd).symm.le

#print axioms firstRow
#print axioms secondRow


open V3Main
include good
theorem next (hs : standard M) (hg : Good3 M (valuation M)) (ht : Twins M (valuation M))
    (hz : col M (M.length-1) ≠ (0,0,0)) (hn : 2 ≤ n)
    (hc : ∀ {r L}, ThirdRow.Case M r L → ∀ k, AtCentre M r (k+2))
    (gg : ∀ m, Good3 (expand M m) (valuation (expand M m)))
    (hh : Twins (expand M (n-1)) (valuation (expand M (n-1)))) :
    Twins (expand M n) (valuation (expand M n)) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  obtain ⟨r,hr⟩ := parLast_of X.e00 X.r01 X.r12 hz
  have hl := par_lt _ _ _ _ hr
  let L := M.length-1-r
  have hp : 0 < L := by unfold L;omega
  have ht' : r+L+1 = M.length := by unfold L;omega
  have he : M.length-1 = r+L := by omega
  rw [he] at hr
  intro m i j hi hj hij hnext heq h₁ h₂
  have ha : Adj (expand M n) m i j := ⟨hi,hj,hij,hnext,heq,h₁,h₂⟩
  have pre (hu : Below M (n+3)) :
      j < r+L → (valuation (expand M n)).v j ≤ (valuation (expand M n)).v i := by
    intro hj'
    have hn' : standard (expand M n) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
    obtain ⟨A,hA⟩ := expansion_prefix M (show 1 ≤ n by omega)
    rw [expand_one,he] at hA
    have hc : (expand M n).take (r+L) = M.take (r+L) := by
      rw [hA,List.take_append_of_le_length (by rw [List.length_take];omega),List.take_take,
        Nat.min_self]
    apply earlier good hs hn' hg (gg n) ht' hc ht ha hj'
    obtain ⟨B,hB⟩ := expansion_prefix M (show n ≤ n+3 by omega)
    have hb := take_sub good (M:=expand M (n+3)) ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩ (gg _)
      (mem_children hj).2 (by rw [hB,List.length_append];omega)
    rw [show (expand M (n+3)).take (expand M n).length = expand M n by rw [hB];simp] at hb
    exact hb.trans (hu j (by omega))
  by_cases hz' : entry M 2 (r+L) = 0
  · by_cases hy : entry M 1 (r+L) = 0
    · have hrow : TRIO.srow M (r+L) = 0 := by rw [TRIO.srow,← entry_eq,← entry_eq,hz',hy];rfl
      rw [hrow] at hr
      have h : Horizontal.Case M r L := ⟨hs,ht',hp,hr,hy,hg⟩
      exact (Nat.lt_or_ge j (r+L)).elim (pre (firstRow good h n (gg _))) (copy_zero good h ht hn ha)
    have hrow : TRIO.srow M (r+L) = 1 := by
      rw [TRIO.srow,← entry_eq,← entry_eq,hz'];split_ifs <;> omega
    rw [hrow] at hr
    have hx := anc0_e0_lt (anc0_of_par M 1 _ _ hr) (by omega)
    have h : Pivot.Case M r L (entry M 0 (r+L) - entry M 0 r) :=
      ⟨hs,ht',hp,by omega,hr,hz'⟩
    exact (Nat.lt_or_ge j (r+L)).elim (pre (secondRow good h hg n)) (copy_one good h hn (gg _) hh ha)
  have hrow : TRIO.srow M (r+L) = 2 := by
    rw [TRIO.srow,← entry_eq];split_ifs <;> omega
  rw [hrow] at hr
  have h : ThirdRow.Case M r L := ⟨hs,ht',hp,hr⟩
  have H : OrderProof.Scene M (expand M (n+3)) r L (h.prev.choose) (n+3) :=
    ⟨h,h.prev.choose_spec,by omega,rfl⟩
  have hb : Below M (n+3) := fun i hi => (old good H hg (hc h (n+1)) i (by omega)).2
  exact (Nat.lt_or_ge j (r+L)).elim (pre hb) (copy_two good h hn (gg _) (gg _) hh ha)

#print axioms next
end LocalOrder

end Ytosk.Inverse.Regularity

