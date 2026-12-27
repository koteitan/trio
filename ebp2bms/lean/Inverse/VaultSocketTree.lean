import Inverse.VaultSocketRun

/-! # Substitution of the value of a whole tree, without assuming rank preservation -/
namespace Ytosk.Inverse.Socket
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable (he : N = P ++ liftBy (d+1) M) (hs : standard N) (hp : Atomic P)
  (hm : standard M) (ha : Atomic M)

include he hp hm
theorem ground : Woods.Ground N P M d := by
  have hl : P.length + M.length = N.length := by simp [he,lift_length]
  refine ⟨hl.le,?_,List.length_pos_iff.mpr hp.1,(sInvX_std' hm.1).resolve_left hm.2,fun h => (hl.not_lt h).elim⟩
  rw [hl,List.take_length,slice_shift,he,lift_shift]

omit hm in
theorem atomic : Atomic N := by
  have hl := List.length_pos_iff.mpr hp.1
  refine ⟨List.length_pos_iff.mp (by rw [he,List.length_append];omega),?_⟩
  intro i hi h
  rcases lt_or_ge i P.length with hh|hh
  · rw [he,← entry_take _ _ hh,List.take_left];exact hp.2 _ hi hh
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [he,List.length_append,lift_length] at h
  rw [he,Blocks.ent_right,Woods.lift_entry _ (by omega : i < M.length)];omega

include ha
theorem mark : Hole N P.length ∧ N.take (P.length+1) = P ++ [(d+1,0,0)] := by
  have g := ground he hp hm
  have hl := List.length_pos_iff.mpr ha.1
  have hh : P.length + M.length = N.length := by simp [he,lift_length]
  have h₀ : col M 0 = (0,0,0) := Principal.head (⟨_,hm⟩ : trio.State)
  have ht : N.take (P.length+1) = P ++ [(d+1,0,0)] := by
    rw [he,List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left,lift_shift]
    cases M with
    | nil => contradiction
    | cons c R => change c = _ at h₀;subst c;simp [TRIO.shiftr01]
  have hc : col N P.length = (d+1,0,0) := by
    rw [← col_take N (Nat.lt_succ_self _),ht];exact Blocks.col_right _ [(d+1,0,0)] 0
  refine ⟨⟨by omega,e2_of_col hc,?_,?_⟩,ht⟩
  · intro i hi hi'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi.le
    rw [e0_of_col hc,g.at_row (by omega)]
    have := ha.2 i (by omega) (by omega);omega
  intro i j hi hi' hu
  have h := g.source hi (by omega) hu
  rcases h.1.eq_or_lt with rfl|h'
  · have := h.2;rw [e0_of_col hc] at this;omega
  exact h'

include hs
theorem placed : (valuation N).o P.length = evaluate M := by
  have g := ground he hp hm
  have hc := consistent hs.1 hs.2
  have hv : Cons (liftBy d M) (Graft.inside P (valuation N)) := by
    apply restrict (weak d g.inv)
    change ∀ i, P.length ≤ i → i < (slice d P M).length →
      (valuation N).o i = oRhs (slice d P M) (valuation N) i ∧
      (valuation N).v i = vRhs (slice d P M) (valuation N) i
    rw [slice_length,← g.pre]
    intro i hi hl
    rw [g.same_o hl hi,g.same_v hl hi]
    exact hc i (hl.trans_le g.size)
  obtain ⟨rk,hrk⟩ := rk_std hm.1 hm.2
  rw [Weak.atomic_root ha hm.1 hm.2]
  exact (cons_unique (revert_lift g.inv hv) (consistent hm.1 hm.2) hrk 0 (List.length_pos_iff.mpr ha.1)).1

theorem plug : evaluate N = applyAt P (d+1) (evaluate M) := by
  obtain ⟨h,ht⟩ := mark he hp hm ha
  have hg := h.result hs (List.length_pos_iff.mpr hp.1)
  rw [ht,placed he hs hp hm ha] at hg
  rw [Weak.atomic_root (atomic he hp) hs.1 hs.2]
  exact hg.symm

#print axioms plug
end Ytosk.Inverse.Socket
