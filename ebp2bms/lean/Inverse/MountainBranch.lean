import Inverse.Mountain

/-! # Deleting and filling the last column inside an arbitrary marked branch -/
namespace Ytosk.Inverse.Mountain
open T Levels Forest
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
variable {a x y v b w u t p q μ η : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}
variable {g : T}
open Badge (Layout Reading Floor Located marked)

open Normal (leaf_cof leaf_fs idx_succ)

theorem Link.leaf (h : Link a x b r z) : feed a b r z = app b (node r z) :=
  (h.cases.resolve_right (fun hv => (z_le _).not_gt (above hv.2.2.1))).leaf

theorem Link.insert (h : Link a x b (k+1) z) (ha : idx k ≤ a)
    (ho : isOT (node k v) = true) (hp : isOT (psi a (app b (node k v)) z) = true) :
    Link a x b k v ∧ feed a b k v = app b (node k v) := by
  obtain ⟨hf,he⟩ := (h.cases.resolve_right (fun hv => (z_le _).not_gt (above hv.2.2.1))).insert ha ho hp
  exact ⟨⟨fun _ hl => (ha.not_gt hl).elim,.inl hf⟩,he⟩

inductive Branch g (k : Nat) : T → Nat → Mat → Nat → T → Prop
  | leaf {a x b : T} {d : Nat} {L : Mat} :
      Run g a d L x b → Link a x b k z →
      Branch g k a d L d (app b (node k z))
  | up {a x b y : T} {d e r : Nat} {L R : Mat} :
      Run g a d L x b → Branch g k (idx r) (d+1) R e y → natT k < idx r → Link a x b r y →
      Branch g k a d (L ++ (d,r+1,0)::R) e (feed a b r y)

theorem Branch.data (h : Branch g k a d A e y) :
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

theorem Branch.full (h : Branch g k a d A e y) :
    ∃ x, Run g a d (A ++ [(e,k+1,0)]) x y := by
  induction h with
  | leaf hp hf => rw [← hf.leaf]; exact ⟨_,hp.attach .nil hf⟩
  | up hp _ _ hf ih =>
    obtain ⟨_,h⟩ := ih
    rw [List.append_assoc,List.cons_append]; exact ⟨_,hp.attach h hf⟩

theorem Branch.drop (h : Branch g k a d A e y) (ha : isOT a = true) :
    ∃ x v, Run g a d A x v ∧ isOT (psi a v z) = true ∧ Lhd z v y ∧
      Shape a y v ∧ v ≤ fs y z ∧ (Mass v → y = app v (node k z)) := by
  induction h with
  | @leaf a x b d L hp hf =>
    have ho := hf.parent
    rw [hf.leaf] at ho
    have hn : node k z ≠ z := by simp [node]
    refine ⟨x,b,hp,ot_prefix ho,?_,⟨b,idx k,z,z,rfl,by simp,.inl rfl⟩,?_,fun _ => rfl⟩
    · simpa using lhd_app b (lhd_zero (η := z) hn)
    rw [fs_app _ hn,leaf_fs,app_z_right]
  | @up a x b y d e r L R hp hr hl hf ih =>
    obtain ⟨w,v,hw,ho,hh,hs,hv,he⟩ := ih (isOT_natT _)
    obtain ⟨hf',h',hs',hb⟩ := hf.drop ha ho hh hs he hl hr.data.2.1 hr.data.2.2 hv
    exact ⟨_,_,hp.attach hw hf',hf'.parent,h',hs',hb,fun hz => (hf'.not_mark hz).elim⟩
/-- An entire copy beginning at the row-one parent. -/

def Piece (g : T) (k d : Nat) (M : Mat) (v : T) : Prop :=
  ∃ L x, M = (d,k+1,0)::L ∧ Run g (idx k) (d+1) L x v ∧ isOT (node k v) = true

theorem Piece.ot (h : Piece g k d M v) : isOT (node k v) = true := by
  obtain ⟨_,_,_,_,ho⟩ := h; exact ho

theorem Branch.fill (h : Branch g (k+1) a d A e y) (ha : idx k ≤ a) (hg : Piece g k e M v)
    (hp : isOT (psi a (fs y (node k v)) z) = true) :
    ∃ x, Run g a d (A ++ M) x (fs y (node k v)) := by
  have hv : Valid (node (k+1) z) (node k v) := by
    refine ⟨hg.ot,?_⟩
    rw [leaf_cof]; simpa only [node,← idx_succ] using Normal.leaf_lt k v
  induction h with
  | @leaf a x b d L h hf =>
    obtain ⟨R,w,rfl,hr,ho⟩ := hg
    rw [fs_app _ (by simp [node]),leaf_fs] at hp ⊢
    obtain ⟨hf',he⟩ := hf.insert ha ho hp
    rw [← he]; exact ⟨_,h.attach hr hf'⟩
  | @up a x b y d e r L R h hu hl hf ih =>
    obtain ⟨_,hc,ht⟩ := hu.data
    have hy : y ≠ z := by intro e; rw [e] at hc; contradiction
    have hn := cof_psi_pass hy hc hl
    have hv' : Valid (node r y) (node k v) := by
      unfold Valid at hv ⊢
      rw [show cof (node r y) = _ from hn]; rw [leaf_cof] at hv; exact hv
    obtain ⟨ho,hs⟩ := fs_ot_lt hf.child hv'
    rw [node,fs_psi_pass hy hc hl] at ho hs
    have hl' : fs y (node k v) < y := by
      rcases psi_lt_psi_z_iff.mp hs with he|he
      · exact (lt_irrefl _ he).elim
      exact he.2
    have he := hf.pass hy hc hl ht (by simp [node] : node k v ≠ z)
      (by rw [fsD_eq_fs hc];exact ho) (by rw [fsD_eq_fs hc];exact hl')
    rw [fsD_eq_fs hc,fsD_eq_fs (show cof (feed a b r y) = .big (natT (k+1)) from
      cof_step hf.child hn)] at he
    rw [he] at hp ⊢
    obtain ⟨_,hg'⟩ := ih (le_of_lt hl) hg ho
    rw [List.append_assoc,List.cons_append]
    exact ⟨_,h.attach hg' (hf.replace ho hl' hp)⟩

theorem Branch.fill_zero (h : Branch g 0 a d A e y) (ht : Tree M v) (hn : v ≠ z)
    (hp : isOT (psi a (fs y v) z) = true) :
    Body g a d (A ++ liftBy e M) (fs y v) := by
  induction h with
  | @leaf a x b d L h hf =>
    rw [fs_app _ (by simp [node]),leaf_fs]
    refine ⟨L,x,b,M,v,rfl,rfl,h,ht,isOT_app_of h.ot ht.data.2.2.ot ?_⟩
    intro q hq
    exact (head_le_self _).trans ((val_lt_Om1 (Tower.val ht)).le.trans (summand_ge_of_app hf.raw hq))
  | @up a x b y d e r L R h hu hl hf ih =>
    obtain ⟨_,hc,hq⟩ := hu.data
    have hy : y ≠ z := by intro e; rw [e] at hc; contradiction
    have hv' : Valid (node r y) v := by
      refine ⟨ht.data.2.2.ot,?_⟩
      rw [node,cof_psi_pass hy hc hl]; exact val_lt_Om1 (Tower.val ht)
    obtain ⟨ho,hs⟩ := fs_ot_lt hf.child hv'
    rw [node,fs_psi_pass hy hc hl] at ho hs
    have hl' : fs y v < y := by
      rcases psi_lt_psi_z_iff.mp hs with he|he
      · exact (lt_irrefl _ he).elim
      exact he.2
    have he := hf.pass hy hc hl hq hn
      (by rw [fsD_eq_fs hc];exact ho) (by rw [fsD_eq_fs hc];exact hl')
    rw [fsD_eq_fs hc,fsD_eq_fs (show cof (feed a b r y) = .big (natT 0) from
      cof_step hf.child (cof_psi_pass hy hc hl))] at he
    rw [he] at hp ⊢
    rw [List.append_assoc,List.cons_append]
    exact (h.join (ih ho) (hf.replace ho hl' hp)).body


#print axioms Branch.drop
#print axioms Branch.fill
end Ytosk.Inverse.Mountain
