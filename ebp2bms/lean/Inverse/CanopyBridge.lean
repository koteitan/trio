import Inverse.CanopyExact

/-! # Interleaving actual matrices when the last argument exceeds one -/
namespace Ytosk.Inverse.Canopy
open T Forest Graft Relation
open Stack (Tree)
open Mountain (Cargo)
open Principal (standard)
open Googology.Notation.ExBuchholz
variable {S : Cargo} {x : T} {M : Mat} {L : List T}

structure Images (t : T) (A : Mat) : Prop where
  omega : cof t = .omega
  basic : ∀ n, ∃ B : trio.State, run? (writeTerm (fs t (natT (n+1)))) = some B.1
  copies : ∀ n, ∃ y, run? (writeTerm y) = some (expand A (n+1))

theorem images_of_good (h : Good (S ++ [(M,x)])) (hb : Bounded (S ++ [(M,x)]))
    (hd : Grove.Diagonal.Sorted (S ++ [(M,x)])) (hu : Below (S ++ [(M,x)])) (hx : x ≠ one) :
    Images (target (S ++ [(M,x)])) (trunk (S ++ [(M,x)])) := by
  obtain ⟨ht,hm⟩ : Tree M x ∧ M ≠ [] := h.pos _ (List.mem_append_right _ List.mem_cons_self)
  by_cases hz : col M (M.length-1) = (0,0,0)
  · refine ⟨(repeat_fs S ht hm hz).1,fun n => ?_,fun n => ⟨_,commute h hb hz (n+1) (.inr hx)⟩⟩
    have he := commute h hb hz (n+1) (.inr hx)
    exact ⟨⟨_,(run_sound he).1⟩,he⟩
  have hc := (Tower.limit_cof ht hm hz).2
  have hf := limit_fs S M hc
  have hr {N : Mat} {y : T} (hn : Tree N y) (hp : N ≠ []) (hl : y < x) :
      run? (writeTerm (target (S ++ [(N,y)]))) = some (trunk (S ++ [(N,y)])) := by
    apply (changed h.pos.left hu hd hn hp hl).run
    intro p hm
    rcases List.mem_append.mp hm with ha|ha
    · exact hb p (List.mem_append_left _ ha)
    rw [List.mem_singleton.mp ha]
    exact hl.le.trans (hb _ (List.mem_append_right _ List.mem_cons_self))
  refine ⟨hf.1,fun n => ?_,fun n => ?_⟩
  · obtain ⟨ho,hl⟩ := Normal.omega_ot ht.data.2.2.ot hc (n+1)
    have ht' := bits_tree ho (hl.le.trans (hb _ (List.mem_append_right _ List.mem_cons_self)))
    have hn : bits (fs x (natT (n+1))) ≠ [] := by
      intro he
      rw [he] at ht'
      have hh := Nested.increasing hc (Nat.lt_succ_self n)
      exact not_lt_z _ (hh.trans_eq ht'.eval.symm)
    have he := hr ht' hn hl
    refine ⟨⟨_,(run_sound he).1⟩,?_⟩
    rw [hf.2,target_eq]
    rw [target_eq] at he
    exact he
  have hn : expand M (n+1) ≠ [] := by
    intro e
    have hl := (Woods.tree_lt (D:=trio.step ht.cut.last n) (E:=trio.step ht.cut.last (n+1))
      (ht.child hm n).1 (ht.child hm (n+1)).1).mp (Groups.strict_steps hm hz n)
    rw [e] at hl
    exact not_lt_z _ hl
  have hh := hr (ht.child hm (n+1)).1 hn (ht.child hm (n+1)).2
  refine ⟨_,hh.trans (congrArg some ?_)⟩
  rw [end_eq,end_eq,piece_eq,piece_eq,← List.append_assoc,← List.append_assoc]
  exact (Woods.move 1 _ (M:=M) (Peel.move ht.cut.last hm hz) (n+1)).2.symm

theorem images (h : Valid (L ++ [x])) (hx : x ≠ one) :
    Images (input (L ++ [x])) (output (L ++ [x])) := by
  obtain ⟨hp,hu,hd⟩ := h.data
  have hb : Bounded (pairs (L ++ [x])) := by
    intro p hm
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    exact (h.2.1 y hy).2.2
  rw [← target_pairs,output]
  simp only [pairs,List.map_append,List.map_cons,List.map_nil] at hp hu hd hb ⊢
  exact images_of_good (good hp hu hd) hb hd hu hx

private theorem path {a b : T} {D E : trio.State}
    (ha : run? (writeTerm a) = some D.1) (hb : run? (writeTerm b) = some E.1)
    (hl : a < b) : TransGen trio.Rel D E := by
  apply BMRank.rank_lt_iff.mp
  apply Peel.lex.mpr
  exact run_mono ha hb (by simpa only [read_write] using hl)

/-- Every translated positive basic term lies strictly below a copy,
    which lies strictly below a later translated basic term. -/
theorem sandwich {t : T} {D : trio.State} (hi : Images t D.1)
    (h : convert? t = some D.1) (k : Nat) :
    ∃ (i j : Nat) (B C : trio.State), k < i ∧ i < j ∧
      run? (writeTerm (fs t (natT (k+1)))) = some B.1 ∧
      run? (writeTerm (fs t (natT (j+1)))) = some C.1 ∧
      TransGen trio.Rel B (trio.step D i) ∧ TransGen trio.Rel (trio.step D i) C := by
  have hs := converted_steps h
  have ht := sound h
  have he := val_unique (evaluate_val D.2.1 D.2.2) ht.2.1
  have hc := hs.covers
  unfold Remaining.At at hc
  rw [he] at hc
  obtain ⟨i,hi',hl,hu⟩ := hc.2 (k+2)
  obtain ⟨j,hj⟩ := fs_cof_omega _ hc.1 hi.omega _ (hs.valid i) hu
  obtain ⟨B,hb⟩ := hi.basic k
  obtain ⟨C,hc'⟩ := hi.basic (i+j+1)
  have hx : ∃ y, run? (writeTerm y) = some (trio.step D i).1 := by
    cases i with
    | zero => omega
    | succ n => exact hi.copies n
  obtain ⟨y,hy⟩ := hx
  have hh := eval_run (D:=trio.step D i) hy
  rw [read_write] at hh
  change evaluate (expand D.1 i) = y at hh
  refine ⟨i,i+j+1,B,C,by omega,by omega,hb,hc',path hb hy ?_,path hy hc' ?_⟩
  · exact ((Nested.increasing hi.omega (Nat.lt_succ_self (k+1))).trans_le hl).trans_eq hh
  rw [← hh]
  exact hj.trans (Nested.increasing hi.omega (show j < i+j+1+1 by omega))

#print axioms images
#print axioms sandwich
end Ytosk.Inverse.Canopy
