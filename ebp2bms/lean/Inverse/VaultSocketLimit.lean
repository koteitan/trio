import Inverse.VaultSocketChange

/-! # One scalar operation for both the diagonal and all of its nonempty copies -/
namespace Ytosk.Inverse.Socket
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

open Incline.Projection (Diag)
variable (h : Diag P E d) (ha : Atomic P)

theorem final_entry (he : N = P ++ [(d+1,e,0)]) (hn : standard N) (hp : Atomic P) :
    evaluate N = applyAt P (d+1) ((valuation N).o P.length) := by
  let Q := P ++ [(d+1,0,0)]
  have hc : col N P.length = (d+1,e,0) := by rw [he];exact Blocks.col_right _ [(d+1,e,0)] 0
  have hq : col Q P.length = (d+1,0,0) := Blocks.col_right _ [(d+1,0,0)] 0
  have hl : N.length = P.length+1 := by simp [he]
  have t : Twin N Q P.length := ⟨hl,by simp [Q],by simp [he,Q],
    (e0_of_col hc).trans (e0_of_col hq).symm,e2_of_col hc,e2_of_col hq⟩
  have hs : Hole N P.length := by
    refine ⟨by omega,t.a,by intros;omega,?_⟩
    intro i j hi hi' hu
    unfold upg at hu
    rw [if_pos (Or.inr (Or.inr (by omega)))] at hu;contradiction
  have hp' := List.length_pos_iff.mpr hp.1
  have hN : Atomic N := by
    refine ⟨List.length_pos_iff.mp (by omega),?_⟩
    intro i hi hi'
    rcases (show i ≤ P.length by omega).eq_or_lt with rfl|hh
    · rw [e0_of_col hc];omega
    rw [he,← entry_take _ _ hh,List.take_left];exact hp.2 _ hi hh
  have H := hs.result hn hp'
  rw [← hl,List.take_length,hl] at H
  rw [Weak.atomic_root hN hn.1 hn.2,← H]
  exact (t.same_run _ _ hp').1

include h
theorem value : (valuation E.1).o P.length = Om one := by
  have hc : col E.1 P.length = (d+1,1,0) := by rw [h.eq];exact Blocks.col_right _ [(d+1,1,0)] 0
  have hl : P.length+1 = E.1.length := by simp [h.eq]
  have h0 : col E.1 0 = (0,0,0) := Principal.head E
  have g := consistent E.2.1 E.2.2
  have hg := g P.length (by omega)
  rw [hg.1,oRhs,children_last_nil hl,hg.2,vRhs,e1_of_col hc,e2_of_col hc,if_neg (by decide),
    if_pos rfl,h.par,vOpt,(g 0 (by omega)).2,vRhs,e1_of_col h0,if_pos rfl,upg,
    if_pos (Or.inr (Or.inr hl))]
  rfl

include ha
theorem limit : evaluate E.1 = applyAt P (d+1) (Om one) := by
  rw [final_entry h.eq E.2 ha,value h]

theorem scalar : Remaining.At E.1 ↔
    Converges (applyAt P (d+1)) (evaluate P) (applyAt P (d+1) (Om one)) := by
  rw [criterion h ha,limit h ha]

#print axioms final_entry
#print axioms limit
#print axioms scalar
end Ytosk.Inverse.Socket

