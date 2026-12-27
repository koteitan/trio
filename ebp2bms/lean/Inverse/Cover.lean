import Inverse.WoodStep

/-! # Transferring cofinality through a countable final summand -/
namespace Ytosk.Inverse.Woods
open T Relation Forest Graft Groups
open Stack (Tree Roots)
open Principal (standard)
open BMRank (rank value)
variable {P A M N : Mat} {x y b : T} {d n : Nat} {F : T → T} {D E S : trio.State}

theorem tree_rank (h : Tree D.1 x) : rank D = value x := by
  have hc : Certified D.1 := by unfold Certified; rw [h.eval]; exact h
  exact (BMRank.of_tree hc).2.trans (congrArg value h.eval)

theorem tree_lt (h : Tree D.1 x) (g : Tree E.1 y) :
    rank D < rank E ↔ x < y := by
  rw [tree_rank h,tree_rank g,BMRank.value_lt h.data.2.2.ot g.data.2.2.ot]

theorem cofinal_tree (hn : D.1 ≠ []) (hr : Roots D.1 x)
    (h : ∀ i, ∃ E : trio.State, rank (trio.step D i) < rank E ∧ rank E < rank D ∧
       ∃ y, Tree E.1 y ∧ y < x)
    (g : ∀ y, isOT y = true → y < x → ∃ E : trio.State, rank E < rank D ∧
       ∃ u, Tree E.1 u ∧ y < u) : Tree D.1 x := by
  have hh (i : Nat) : Certified (trio.step D i).1 ∧ evaluate (trio.step D i).1 < x := by
    obtain ⟨E,hi,_,y,ht,hy⟩ := h i
    have hc := ht.path E rfl (BMRank.rank_lt_iff.mp hi).to_reflTransGen
    exact ⟨hc,((tree_lt hc ht).mp hi).trans hy⟩
  refine .node (fun n => evaluate (trio.step D n).1) D.2.1 D.2.2 hr
    (fun n _ => (hh n).1) (fun n _ => (hh n).2) ?_
  intro y hy hl
  obtain ⟨E,he,u,ht,hu⟩ := g y hy hl
  rw [BMRank.eqn D hn,Ordinal.lt_iSup_iff] at he
  obtain ⟨i,hi⟩ := he
  exact ⟨i,hu.le.trans (le_of_not_gt (fun h' => (Order.lt_succ_iff.mp hi).not_gt
    ((tree_lt (hh i).1 ht).mpr h')))⟩

theorem compare (A : Mat) (d : Nat) :
    TRIO.seqlex (A ++ liftBy d M) (A ++ liftBy d N) ↔ TRIO.seqlex M N := by
  rw [TRIO.seqlex_append_cancel,lift_shift,lift_shift,TRIO.seqlex_shiftr01]

def Induction (P : Mat) (b : T) (D : trio.State) :=
  ∀ (E : trio.State), rank E < rank D → ∀ {u : T}, Represents P b E.1 u →
    isOT u = true → Tree E.1 u

theorem continuity (h : Hole P b A d F) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) ≠ (0,0,0)) (hd : D.1 = A ++ liftBy d M)
    (hr : Roots D.1 (F x)) (ih : Induction P b D) : Tree D.1 (F x) := by
  obtain ⟨hx,hc⟩ := Tower.limit_cof ht hm hz
  have ho := ht.data.2.2.ot
  have hn : D.1 ≠ [] := by
    rw [hd]; exact List.length_pos_iff.mp (by rw [List.length_append,lift_length];
                                               have := List.length_pos_iff.mpr hm; omega)
  have hl := h.fs_omega hx hc
  have hs : standard (A ++ liftBy d M) := hd ▸ D.2
  have hh (j : Nat) : ∃ (B E : trio.State), E.1 = A ++ liftBy d B.1 ∧
      rank E < rank D ∧ Tree B.1 (fs x (natT j)) ∧ Tree E.1 (fs (F x) (natT j)) := by
    have hf := fs_ot_lt ho ⟨isOT_natT j,by rw [hc]; exact ⟨j,rfl⟩⟩
    let B := ht.cut.descend _ hf.1 ht.cut.last .refl (hf.2.le.trans_eq ht.eval.symm)
    have hb := ht.path ht.cut.last rfl B.2.1
    have hb' : Tree B.1.1 (fs x (natT j)) := by
      rw [val_unique (evaluate_val B.1.2.1 B.1.2.2) B.2.2] at hb; exact hb
    have hb0 : rank B.1 < rank ht.cut.last := (tree_lt hb' (show Tree ht.cut.last.1 x from ht)).mpr hf.2
    let E : trio.State := ⟨_,down d h.pos A hs hb0.le⟩
    have he : rank E < rank D := by
      rw [Peel.lex,hd]; exact (compare _ _).mpr (Peel.lex.mp hb0)
    refine ⟨B.1,E,rfl,he,hb',ih E he ?_ ?_⟩
    · rw [(hl j).2]; exact h.fill (.ground hb')
    exact (fs_ot_lt hr.ot ⟨isOT_natT j,by rw [(hl j).1]; exact ⟨j,rfl⟩⟩).1
  apply cofinal_tree hn hr
  · intro i
    obtain ⟨hi,hi'⟩ := ht.child hm i
    obtain ⟨j,hj⟩ := fs_cof_omega _ ho hc _ hi.data.2.2.ot hi'
    obtain ⟨B,E,he,he',hb,ht'⟩ := hh j
    refine ⟨E,?_,he',_,ht',(fs_ot_lt hr.ot ⟨isOT_natT j,by rw [(hl j).1]; exact ⟨j,rfl⟩⟩).2⟩
    rw [Peel.lex,he]
    change TRIO.seqlex (expand D.1 i) _
    rw [hd]
    have hv := Peel.move ht.cut.last hm hz
    have hd' := h.pos
    cases d with
    | zero => omega
    | succ d =>
      rw [(move d A (M := M) hv i).2,compare]
      exact Peel.lex.mp ((tree_lt (D := trio.step ht.cut.last i) hi hb).mpr hj)
  intro y hy hlt
  obtain ⟨j,hj⟩ := fs_cof_omega _ hr.ot (hl 0).1 y hy hlt
  obtain ⟨_,E,_,he,_,ht'⟩ := hh j
  exact ⟨E,he,_,ht',hj⟩
#print axioms continuity
end Ytosk.Inverse.Woods
