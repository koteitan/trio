import Inverse.NormalRoot

/-! # Substituting a countable forest at a terminal level-one column -/
namespace Ytosk.Inverse.Normal
open T Levels Forest
open Groups (liftBy lift_shift)
open Stack (Tree)
variable {a x y v b w u t : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}

theorem small_app (hx : x < Lift.W) (hy : y < Lift.W) : app x y < Lift.W := by
  cases x with
  | z => exact hy
  | psi a b c =>
    exact lt_om_iff.mpr (.inr ((lt_om_iff.mp hx).resolve_left (by simp)))

theorem small_node (k : Nat) (y : T) : node k y < Lift.W :=
  psi_lt_om_iff.mpr (show idx k < wT from psi_lt_psi.mpr (.inr (.inl ⟨rfl,by decide⟩)))

theorem Frame.small (h : Frame a x b r y) (hb : b < Lift.W) (hy : y < Lift.W) :
    feed a b r y < Lift.W := by
  by_cases hz : b = z
  · subst b
    rw [feed,step_first h.child]
    split
    · refine small_app ?_ ?_
      · exact (le_app_self _ _).trans_lt ((hiP_loP (idx r) y).trans_lt hy)
      split
      · exact z_lt_psi _ _ _
      exact small_node r _
    exact small_node r _
  rw [h.append (.inl hz)]
  exact small_app hb (small_node _ _)

theorem tree_small (ht : Tree M v) : v < Lift.W :=
  (val_lt_Om1 (Tower.val ht)).trans (by decide)

theorem Run.small (h : Run a d L x b) : b < Lift.W := by
  induction h with
  | nil => exact z_lt_psi _ _ _
  | snoc _ _ ht _ hf ih ih' => exact hf.small ih (small_app ih' (tree_small ht))

/-- A list of positive-index terms and a possibly empty countable forest. -/
def Body (a : T) (d : Nat) (M : Mat) (y : T) : Prop :=
  ∃ L x b N v, M = L ++ liftBy d N ∧ y = app b v ∧
    Run a d L x b ∧ Tree N v ∧ isOT (app x v) = true

theorem Run.body (h : Run a d L x b) : Body a d L b :=
  ⟨L,x,b,[],z,by simp [lift_nil],by simp,h,empty_tree,by simpa using h.ot⟩

theorem Body.small (h : Body a d M y) : y < Lift.W := by
  obtain ⟨_,_,_,_,_,_,rfl,hr,ht,_⟩ := h
  exact small_app hr.small (tree_small ht)

theorem Body.before (h : Body (idx r) (d+1) M y) (ho : isOT (node r y) = true) :
    Before d (block r d M) (node r y) := by
  obtain ⟨_,_,_,_,_,rfl,rfl,hr,ht,hv⟩ := h
  have hh := Before.ground hr.read.1 ht hv
  have he := normalize r hv
  rw [spArg_app,hr.read.2] at he
  have hy := sp_fold _ _ ho
  rw [sp_eq_spArg] at hy
  rw [(psi.inj hy).2.1] at he
  intro Q t hq hot; exact hh.cons hq he hot

theorem Run.join (hp : Run a d L x b) (h : Body (idx r) (d+1) M y) (hf : Frame a x b r y) :
    Run a d (L ++ block r d M) (app x (node r y)) (feed a b r y) := by
  obtain ⟨_,_,_,_,_,rfl,rfl,hr,ht,hv⟩ := h
  exact hp.snoc hr ht hv hf

theorem Branch.fill_zero (h : Branch 0 a d A e y) (ht : Tree M v) (hn : v ≠ z)
    (hp : isOT (psi a (fs y v) z) = true) :
    Body a d (A ++ liftBy e M) (fs y v) := by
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

#print axioms Branch.fill_zero
end Ytosk.Inverse.Normal
