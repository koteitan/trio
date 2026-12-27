import Inverse.VaultOrderThird
import Ytosk.V3ASibBase

/-! # Preservation of the sibling inequalities by one expansion -/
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

open V3Main
include good
theorem step (hs : standard M) (ht : Twins M (valuation M))
    (hz : col M (M.length-1) ≠ (0,0,0)) (hn : 2 ≤ n)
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
    apply earlier good hs hn' ht' hc ht ha hj'
    obtain ⟨B,hB⟩ := expansion_prefix M (show n ≤ n+3 by omega)
    have hb := take_sub good (M:=expand M (n+3)) ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
      (mem_children hj).2 (by rw [hB,List.length_append];omega)
    rw [show (expand M (n+3)).take (expand M n).length = expand M n by rw [hB];simp] at hb
    exact hb.trans (hu j (by omega))
  by_cases hz' : entry M 2 (r+L) = 0
  · by_cases hy : entry M 1 (r+L) = 0
    · have hrow : TRIO.srow M (r+L) = 0 := by rw [TRIO.srow,← entry_eq,← entry_eq,hz',hy];rfl
      rw [hrow] at hr
      have h : Horizontal.Case M r L := ⟨hs,ht',hp,hr,hy,good _ hs⟩
      exact (Nat.lt_or_ge j (r+L)).elim (pre (firstRow good h n)) (copy_zero good h ht hn ha)
    have hrow : TRIO.srow M (r+L) = 1 := by
      rw [TRIO.srow,← entry_eq,← entry_eq,hz'];split_ifs <;> omega
    rw [hrow] at hr
    have hx := anc0_e0_lt (anc0_of_par M 1 _ _ hr) (by omega)
    have h : Pivot.Case M r L (entry M 0 (r+L) - entry M 0 r) :=
      ⟨hs,ht',hp,by omega,hr,hz'⟩
    exact (Nat.lt_or_ge j (r+L)).elim (pre (secondRow good h n)) (copy_one good h hn hh ha)
  have hrow : TRIO.srow M (r+L) = 2 := by
    rw [TRIO.srow,← entry_eq];split_ifs <;> omega
  rw [hrow] at hr
  have h : ThirdRow.Case M r L := ⟨hs,ht',hp,hr⟩
  exact (Nat.lt_or_ge j (r+L)).elim (pre (thirdRow good h ht n)) (copy_two good h hn hh ha)

#print axioms step

end Ytosk.Inverse.OrderProof

