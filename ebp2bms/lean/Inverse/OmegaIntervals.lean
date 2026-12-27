import Inverse.OmegaShort
import Inverse.OmegaExpand

/-! # The interleaved tower bounds and their limit -/
namespace Ytosk.Inverse.Index.Strip
open T Relation
variable {M P : Mat} {i j k r L p n q d e : Nat} {F : Nat → Prop}
variable {ρ : Valn} {rk : Bool → Nat → Nat} {x y : T}
open BMRank (rank value Correct)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Googology.Goals
variable {A B : trio.State} {f : Nat → Nat} {m : Nat}
open Term (exbOT exbOT_wf)
open Extension (next omegaIndex)
variable {α : exbOT.State}
open OmegaTower (base len spine)
open Levels
open Weak (Form sum_form cons_iff)
open OmegaTower (top matrixAt)
open Forest (Earlier Atomic Certified)
variable {D E : trio.State} {u : Mode}

theorem term_eq (n : Nat) : point .tag (n+2) = term wT (n+1) := by
  rw [point,gate,max_eq_right (by omega)];rfl

theorem tag_lt (h : Short A.1 (n+2)) : evaluate A.1 < term wT (n+1) := by
  obtain ⟨f,h,hq⟩ := h
  rw [← term_eq]
  exact eval_bound h (fun _ => hq)

def endTerm := psi z (Om (add wT one)) z

theorem wall_value : evaluate wall.1 = endTerm := by decide
theorem end_ot : isOT endTerm = true := by decide

theorem point_lt (n : Nat) : point .row n < endTerm :=
  psi_lt_psi_z_iff.mpr (.inr ⟨rfl,gate_max _⟩)

theorem wall_lt (h : Safe A.1) : evaluate A.1 < endTerm := by
  obtain ⟨m,h⟩ := h
  have hl := (fits_iff.mp h).trans (increasing (Nat.lt_succ_self m))
  exact (eval_lt (fits_iff.mpr hl)).trans (point_lt _)

structure Barrier (D : trio.State) (x : T) : Prop where
  value : evaluate D.1 = x
  lower : ∀ {A : trio.State}, rank A < rank D → evaluate A.1 < x
  atom : Atomic D.1
  bounds : Remaining.At D.1

theorem row (n : Nat) : Barrier (layer (n+1)) (point .row (n+1)) := by
  refine ⟨layer_value _,fun h => eval_lt (fits_iff.mpr h),?_,?_⟩
  · change Atomic (base (n+1))
    refine ⟨by simp [OmegaTower.base],fun i hi hl => ?_⟩
    rw [len] at hl
    obtain _|i := i
    · omega
    rw [e0_of_col (vertebra (by omega))];omega
  cases n with
  | zero =>
    have hh : Fan.segment.Inside (layer 1) := (Locate.inside_rank _ _).mpr
      (Peel.lex.mpr (Search.lex_iff.mp (by decide : Search.lex (layer 1).1 Fan.summit.1 = true))).le
    exact Stack.bounds Fan.segment hh (by decide : (layer 1).1 ≠ [])
  | succ n =>
    have he : OmegaTower.runs 0 0 (n+1) 1 = base (n+2) := by
      rw [OmegaTower.runs_next]
      exact List.append_nil _
    rw [show (layer (n+2)).1 = _ from he.symm]
    exact OmegaTower.second_bounds _ _

theorem tag (n : Nat) : Barrier (matrixAt n) (term wT (n+1)) := by
  refine ⟨OmegaTower.value _,fun h => tag_lt (short_iff.mpr h),?_,OmegaTower.bounds _⟩
  change Atomic (top n)
  refine ⟨List.length_pos_iff.mp (by rw [size];omega),fun i hi hl => ?_⟩
  rw [size] at hl
  by_cases he : i = n+3
  · rw [he,e0_of_col (last _)];decide
  obtain _|i := i
  · omega
  rw [e0_of_col (stem (by omega))];omega

theorem boundary : Barrier wall endTerm := by
  refine ⟨wall_value,fun h => wall_lt (safe_iff.mpr h),?_,(local_data _ (by decide : (next omegaIndex).1 ≠ .nil)).1⟩
  refine ⟨by decide,fun i hi hl => ?_⟩
  change i < 4 at hl
  interval_cases i <;> decide

namespace Barrier
variable (b : Barrier D x)
include b

theorem ot : isOT x = true := b.value ▸ b.bounds.1

theorem interval : rank A < rank D ↔
    ∀ B, ReflTransGen trio.Rel B A → evaluate B.1 < x := by
  refine ⟨fun hh _ hr => b.lower ((BMRank.le hr).trans_lt hh), fun h => ?_⟩
  by_contra! hn
  have hr : ReflTransGen trio.Rel D A := by
    rcases hn.eq_or_lt with he|he
    · rw [Common.injective he]
    exact (BMRank.rank_lt_iff.mp he).to_reflTransGen
  exact (h _ hr).ne b.value

theorem tree (h : Earlier D) : Stack.Tree D.1 x := by
  rw [← b.value]
  apply Forest.certify (A := D) h b.atom _ b.bounds
  rw [← Weak.atomic_root b.atom D.2.1 D.2.2]
  exact b.bounds.1

theorem correct (h : Earlier D) : rank D = BMRank.value x := by
  rw [← b.value]
  exact (BMRank.of_tree (A := D) (by unfold Certified;rw [b.value];exact b.tree h)).2

theorem tree_iff : Earlier D ↔ Stack.Tree D.1 x :=
  ⟨b.tree,fun h _ ha => h.path D rfl ha.to_reflTransGen⟩

theorem upper (h : rank A ≤ rank D) (ih : Earlier A) : rank A ≤ BMRank.value x := by
  by_cases he : A.1 = []
  · rw [BMRank.empty he];exact zero_le
  rw [BMRank.eqn _ he]
  apply Ordinal.iSup_le
  intro i
  have hh : trio.Rel (trio.step A i) A := ⟨he,i,rfl⟩
  have hc := BMRank.of_tree (A := trio.step A i) (ih _ (.single hh))
  rw [Order.succ_le_iff,hc.2,BMRank.value_lt hc.1 b.ot]
  exact b.lower ((BMRank.decrease hh).trans_le h)

theorem lower_rank (h : rank D ≤ rank A) (ih : Earlier A) : BMRank.value x ≤ rank A := by
  have hd : Earlier D := fun B hb => ih B (BMRank.rank_lt_iff.mp ((BMRank.lt hb).trans_le h))
  rwa [← b.correct hd]

theorem compare (c : Barrier E y) : rank D < rank E ↔ x < y := by
  refine ⟨fun h => b.value.symm.trans_lt (c.lower h),fun h => ?_⟩
  by_contra! hh
  rcases hh.eq_or_lt with he|he
  · have he' := Common.injective he
    subst E
    exact h.ne (b.value.symm.trans c.value)
  exact h.asymm (c.value.symm.trans_lt (b.lower he))

end Barrier

theorem inside_tag (n : Nat) : rank A < rank (matrixAt n) ↔
    ∀ B, ReflTransGen trio.Rel B A → evaluate B.1 < term wT (n+1) := (tag n).interval

theorem inside_wall : rank A < rank wall ↔
    ∀ B, ReflTransGen trio.Rel B A → evaluate B.1 < endTerm := boundary.interval

theorem wall_rank (h : Earlier wall) : TrioRankAt (next omegaIndex) :=
  (Shield.at_original _ (by decide : (next omegaIndex).1 ≠ .nil)).mpr
    (BMRank.of_tree (A := wall) (by unfold Certified;rw [wall_value];exact boundary.tree h))

end Ytosk.Inverse.Index.Strip
#print axioms Ytosk.Inverse.Index.Strip.inside_tag
#print axioms Ytosk.Inverse.Index.Strip.inside_wall
#print axioms Ytosk.Inverse.Index.Strip.wall_rank
