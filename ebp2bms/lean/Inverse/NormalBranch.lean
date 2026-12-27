import Inverse.NormalTail
/-! # Deleting the final column up to the first index at which the cofinality changes -/
namespace Ytosk.Inverse.Normal
open T Levels Forest
open Stack (Tree)
open Groups (liftBy lift_shift)
variable {a x y v b w u t : T} {r k d e n : Nat} {A L R M : Mat}

theorem empty_tree : Tree [] z := Tree.two (Interval.high_step 0)

theorem Run.attach (h : Run a d L x b) (g : Run (idx r) (d+1) R w u)
    (hf : Frame a x b r u) :
    Run a d (L ++ (d,r+1,0)::R) (app x (node r u)) (feed a b r u) := by
  simpa [lift_nil] using h.snoc g empty_tree (by simpa using g.ot) (by simpa using hf :
    Frame a x b r (app u z))

theorem Frame.leaf (h : Frame a x b r z) : feed a b r z = app b (node r z) :=
  step_append h.child h.ordered (fun hl => (not_lt_z b hl).elim)

theorem Frame.bound (h : Frame a x b r y) (hy : y ≠ z) (hc : cof y = .big u)
    (hl : u < idx r) (ht : Tail u y) (ho : isOT (node r v) = true) (hv : v ≤ fs y z) :
    feed a b r v ≤ fs (feed a b r y) z := by
  apply le_trans _ (h.drop_bound hy hc hl ht)
  rcases hv.eq_or_lt with h'|h'
  · rw [h']
  have hp := cof_psi_pass hy hc hl
  have he := (fs_ot_lt (η := z) h.child ⟨rfl,by rw [node,hp]; exact z_lt_psi _ _ _⟩).1
  rw [node,fs_psi_pass hy hc hl] at he
  have := frame_same (a := a) (b := b) (Ru := z) (Rw := z) ho he h' (z_le _)
  exact le_of_lt (by simpa [app_z_right,feed] using this)

theorem idx_succ (k : Nat) : idx k = succ (natT k) := (nat_succ k).symm.trans (add_one_eq_succ (isOT_natT _))

theorem leaf_cof (k : Nat) : cof (node k z) = .big (natT k) := by
  rw [node,idx_succ]; exact cof_leaf _

theorem leaf_fs (k : Nat) (v : T) : fs (node k z) v = v := by
  rw [node,idx_succ,fs,if_pos rfl,if_neg (show succ (natT k) ≠ z by
    intro h; have := isSucc_succ (natT k); rw [h] at this; contradiction),if_pos (isSucc_succ _)]

/-- A branch under a row-one parent. A excludes the final column at depth e. -/
inductive Branch (k : Nat) : T → Nat → Mat → Nat → T → Prop
  | leaf {a x b : T} {d : Nat} {L : Mat} :
      Run a d L x b → Frame a x b k z →
      Branch k a d L d (app b (node k z))
  | up {a x b y : T} {d e r : Nat} {L R : Mat} :
      Run a d L x b → Branch k (idx r) (d+1) R e y → natT k < idx r → Frame a x b r y →
      Branch k a d (L ++ (d,r+1,0)::R) e (feed a b r y)

theorem Branch.data (h : Branch k a d A e y) :
    isOT (psi a y z) = true ∧ cof y = .big (natT k) ∧ Tail (natT k) y := by
  induction h with
  | @leaf a x b d L _ hf =>
    refine ⟨hf.leaf ▸ hf.parent,?_,.inl ?_⟩
    · rw [cof_app _ (show node k z ≠ z by simp [node]),leaf_cof]
    rw [last_app _ (show node k z ≠ z by simp [node]),node,idx_succ];rfl
  | @up _ _ _ y _ _ _ _ _ _ _ hl hf ih =>
    obtain ⟨_,hc,ht⟩ := ih
    have hn := show y ≠ z from fun e => by rw [e] at hc; contradiction
    exact ⟨hf.parent,cof_step hf.child (cof_psi_pass hn hc hl),
      hf.tail ht hn (not_succ_of_cof_big hc)⟩

theorem Branch.full (h : Branch k a d A e y) :
    ∃ x, Run a d (A ++ [(e,k+1,0)]) x y := by
  induction h with
  | leaf hp hf => rw [← hf.leaf]; exact ⟨_,hp.attach .nil hf⟩
  | up hp _ _ hf ih =>
    obtain ⟨_,h⟩ := ih
    rw [List.append_assoc,List.cons_append]; exact ⟨_,hp.attach h hf⟩

theorem Branch.drop (h : Branch k a d A e y) (ha : isOT a = true) :
    ∃ x v, Run a d A x v ∧ isOT (psi a v z) = true ∧ Lhd z v y ∧
      Shape a y v ∧ v ≤ fs y z := by
  induction h with
  | @leaf a x b d L hp hf =>
    have ho := hf.parent
    rw [hf.leaf] at ho
    have hn : node k z ≠ z := by simp [node]
    refine ⟨x,b,hp,ot_prefix ho,?_,⟨b,idx k,z,z,rfl,by simp,.inl rfl⟩,?_⟩
    · simpa using lhd_app b (lhd_zero (η := z) hn)
    rw [fs_app _ hn,leaf_fs,app_z_right]
  | @up a x b y d e r L R hp hr hl hf ih =>
    obtain ⟨w,v,hw,ho,hh,hs,hv⟩ := ih (isOT_natT _)
    obtain ⟨hf',h'⟩ := hf.drop ha ho hh hs
    have hn : y ≠ z := fun h => not_lt_z _ (h ▸ hh.1)
    exact ⟨_,_,hp.attach hw hf',hf'.parent,h'.1,h'.2,
      hf.bound hn hr.data.2.1 hl hr.data.2.2 ho hv⟩

#print axioms Branch.drop
end Ytosk.Inverse.Normal
