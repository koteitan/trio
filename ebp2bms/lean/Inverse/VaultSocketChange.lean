import Inverse.VaultSocketTwin

/-! # Changing the final second entry while freezing the final o-value -/
namespace Ytosk.Inverse.Socket
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

namespace Twin
variable (t : Twin N Q p)
include t

theorem same (hi : i < p) : oRhs N ρ i = oRhs Q ρ i ∧ vRhs N ρ i = vRhs Q ρ i := by
  have h (j) (hj : j ∈ children N i) :
      cnt N ρ i j = cnt Q ρ i j ∧ bumpTerm N ρ i j = bumpTerm Q ρ i j := by
    have hl := (mem_children hj).2
    rw [t.left] at hl
    rcases (show j ≤ p by omega).eq_or_lt with rfl|hh
    · have hn : col N j ≠ bump N i := fun h => by have z := t.a;rw [e2_of_col h] at z;contradiction
      have hq : col Q j ≠ bump Q i := fun h => by have z := t.b;rw [e2_of_col h] at z;contradiction
      rw [Lift.clean t.a,Lift.clean t.b,bumpTerm,bumpTerm,if_neg hn,if_neg hq];exact ⟨rfl,rfl⟩
    unfold cnt bumpTerm
    rw [t.is_upgrade j,t.topped_eq hh,← bump_take N hi,t.pre,bump_take Q hi,t.column hh,t.kids j]
    exact ⟨rfl,rfl⟩
  constructor
  · unfold oRhs
    rw [List.map_congr_left (fun j hj => (h j hj).1),t.kids]
  unfold vRhs
  rw [List.map_congr_left (fun j hj => (h j hj).2),t.kids,t.ent 1 hi,t.ent 2 hi,
    t.parent 1 hi,t.upgrade (by rw [t.left];omega)]

theorem same_run (x : T) (n : Nat) (hi : i < p) :
    (run N p x n).o i = (run Q p x n).o i ∧ (run N p x n).v i = (run Q p x n).v i := by
  induction n generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have aux (j) (hj : j < Q.length) : (run N p x n).o j = (run Q p x n).o j := by
      rw [t.right] at hj
      rcases (show j ≤ p by omega).eq_or_lt with rfl|hh
      · rw [at_root,at_root]
      exact (ih hh).1
    have h := t.same (ρ:=run N p x n) hi
    simp only [run,if_neg hi.ne,h.1,h.2]
    constructor
    · apply oRhs_congr (ih hi).2
      intro j hj _ _
      exact aux _ (mem_children hj).2
    apply vRhs_congr
    · intro j _ he
      exact (ih ((par_lt _ _ _ _ he).trans hi)).2
    · intro j _ _ he
      have hj := upg_lt (show i < Q.length by rw [t.right];omega) he
      rw [t.right] at hj
      rcases (show j ≤ p by omega).eq_or_lt with rfl|hh
      · obtain ⟨_,_,_,hc,_⟩ := upg_spec he
        have := t.b;rw [e2_of_col hc] at this;contradiction
      exact (ih hh).2
    intro j hj _ _ _ k hk
    exact aux _ (mem_children hk).2

end Twin
#print axioms Twin.same_run
end Ytosk.Inverse.Socket

