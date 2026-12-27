import Inverse.BadgePath
import Ytosk.TwoRowZ
/-! # Dropping a terminal column through any number of marked ancestors -/
namespace Ytosk.Inverse.Badge
open T Levels Forest Graft Relation
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open BMRank (rank)
open Normal (Body Piece block empty_tree many)
variable {F : T → T} {a x y v b w u t : T} {r k d e i n s : Nat} {A B C L R M N P : Mat} {D E : trio.State}

open Normal (Frame feed Tail Branch)

def Shallow (y : T) : Prop :=
  y < Lift.W ∨ ∃ u, y = app Lift.W u ∧ head u < Om (succ (idx 0))

theorem Row.low (h : Row d L x) (v : T) : head (app x (node 0 v)) < Om (succ (idx 0)) := by
  suffices ∀ y, head y < Om (succ (idx 0)) → head (app x y) < Om (succ (idx 0)) from
    this _ (psi_lt_om_iff.mpr (lt_succ_self _))
  induction h with
  | nil => exact fun _ h => h
  | plain _ _ ih =>
    intro y _
    rw [app_assoc]
    exact ih _ (psi_lt_om_iff.mpr (lt_succ_self _))
  | mark _ _ _ ih _ =>
    intro y _
    rw [app_assoc]
    exact ih _ (psi_lt_om_iff.mpr (lt_succ_self _))

theorem upper_frame (h : Shallow y) (hl : Lift.W ≤ b)
    (ho : isOT (psi a (app b (node 0 y)) z) = true) :
    Frame a b b 0 y ∧ feed a b 0 y = app b (node 0 y) := by
  have hh := isOT_arg ho
  have ht := isOT_app_right hh
  have hn : b ≠ z := ((show z < Lift.W by decide).trans_le hl).ne'
  have hf : b < y → Om a < node 0 y → hiP (idx 0) y = b ∧ loP (idx 0) y ≠ z := by
    intro hv _
    rcases h with h|⟨u,he,hu⟩
    · exact (hl.not_gt (hv.trans h)).elim
    have he' : split y (psi (succ (idx 0)) z z) = (Lift.W,u) := by
      rw [he];apply split_app_of _ (.inr hu)
      intro q hq
      rw [List.mem_singleton.mp hq];decide
    have hn' : u ≠ z := by intro h;rw [h,app_z_right] at he;exact hl.not_gt (hv.trans_eq he)
    have hb : Lift.W = b := by
      by_contra hn
      obtain ⟨w,rfl,hw,hw'⟩ := between_app (A := Lift.W) (x := z) (y := u)
        (by simpa using hl.lt_of_ne hn) (hv.le.trans_eq he)
      have hw'' : head w ∈ summands (app Lift.W w) := by
        rw [summands_app]; apply List.mem_append_right
        cases w with
        | z => exact (lt_irrefl _ hw).elim
        | psi => exact List.mem_cons_self
      have hu' : head u ∈ summands u := by
        cases u with
        | z => contradiction
        | psi => exact List.mem_cons_self
      have hm := lo_summands_lt ht
      rw [he'] at hm
      have hg : head w ≤ head u := by
        rcases hw'.eq_or_lt with h|h
        · rw [h]
        exact head_le_of_lt h
      exact (summand_ge_of_app hh hw'').not_gt (hg.trans_lt (hm _ hu'))
    rw [hiP,loP,he']
    exact ⟨hb,hn'⟩
  have he : feed a b 0 y = app b (node 0 y) := step_append ht hh hf
  exact ⟨⟨ht,by rw [he];exact ho,hh,hh,fun _ => hf,fun hz => (hn hz).elim⟩,he⟩

structure Drop (y v : T) : Prop where
  cof : Ytosk.cof y = .big z
  tail : Tail z y
  small : Shallow y
  ot : isOT (node 0 v) = true
  less : Lhd z v y
  shape : Shape (idx 0) y v
  bound : v ≤ fs y z

theorem Drop.ne (h : Drop y v) : y ≠ z := by intro e; have := h.cof;rw [e] at this;contradiction

theorem Drop.up (h : Drop y v) (ha : isOT a = true) (hl : Lift.W ≤ b)
    (ho : isOT (psi a (app b (node 0 y)) z) = true) :
    Ytosk.cof (app b (node 0 y)) = .big z ∧ Tail z (app b (node 0 y)) ∧
    isOT (psi a (app b (node 0 v)) z) = true ∧ Lhd z (app b (node 0 v)) (app b (node 0 y)) ∧
    Shape a (app b (node 0 y)) (app b (node 0 v)) ∧
    app b (node 0 v) ≤ fs (app b (node 0 y)) z := by
  obtain ⟨hf,he⟩ := upper_frame h.small hl ho
  obtain ⟨hf',hh,hs⟩ := hf.drop ha h.ot h.less h.shape
  have hu := hf.bound h.ne h.cof (Hole.idx_pos _) h.tail h.ot h.bound
  have he' := hf'.append (.inl (((show z < Lift.W by decide).trans_le hl).ne'))
  have hv := hf'.parent
  have ht := hf.tail h.tail h.ne (not_succ_of_cof_big h.cof)
  rw [he'] at hv
  rw [he] at ht
  rw [he,he'] at hh hu hs
  exact ⟨by rw [cof_app _ (by simp [node])];exact cof_psi_pass h.ne h.cof (Hole.idx_pos _),
    ht,hv,hh,hs,hu⟩


def Step (x u : T) : Prop :=
  ∀ {a b : T}, isOT a = true → Lift.W ≤ b → isOT (psi a (app b x) z) = true →
    cof (app b x) = .big z ∧ Tail z (app b x) ∧ isOT (psi a (app b u) z) = true ∧
      Lhd z (app b u) (app b x) ∧ Shape a (app b x) (app b u) ∧ app b u ≤ fs (app b x) z

theorem Step.leaf : Step (node 0 z) z := by
  intro a b _ _ ho
  have hn : node 0 z ≠ z := by simp [node]
  rw [app_z_right]
  refine ⟨by rw [cof_app _ hn,Normal.leaf_cof];rfl,.inl ?_,ot_prefix ho,?_,
    ⟨b,idx 0,z,z,rfl,by simp,.inl rfl⟩,?_⟩
  · rw [last_app _ hn,node,Normal.idx_succ];rfl
  · simpa using lhd_app b (lhd_zero (η := z) hn)
  rw [fs_app _ hn,Normal.leaf_fs,app_z_right]

theorem Step.close (h : Step (node 0 x) u) (g : Slot P b A d F) (hl : Lift.W ≤ b)
    (ho : isOT (F (node 0 x)) = true) :
    ∃ t w, F (node 0 x) = psi z t z ∧ F u = psi z w z ∧ cof t = .big z ∧
      SeedOK z t z (psi z w z) ∧ ∀ η, psi z (fs t η) z = F (fs (node 0 x) η) := by
  induction g generalizing x u with
  | @root L y hf =>
    obtain ⟨hc,_,hv,hh,_,hu⟩ := h rfl (hl.trans (le_app_self _ y)) ho
    exact ⟨_,_,rfl,rfl,hc,seedOK_of_lhd ho hc (lt_irrefl' _) hv hu hh,
      fun η => by rw [fs_app _ (by simp [node])];rfl⟩
  | @child A d F L y hg hf ih =>
    have hp := hg.arg_ot ho
    obtain ⟨hc,ht,hv,hh,hs,hu⟩ := h (isOT_natT 1) (le_app_self Lift.W y) hp
    have hd : Drop (app (app Lift.W y) (node 0 x)) (app (app Lift.W y) u) :=
      ⟨hc,ht,.inr ⟨_,app_assoc _ _ _,hf.low _⟩,hv,hh,hs,hu⟩
    have h' : Step (node 0 (app (app Lift.W y) (node 0 x))) (node 0 (app (app Lift.W y) u)) :=
      fun ha hl ho => hd.up ha hl ho
    obtain ⟨t,w,he,he',hc',hseed,hfs⟩ := ih h' ho
    refine ⟨t,w,he,he',hc',hseed,?_⟩
    intro η
    rw [hfs,node,fs_psi_pass hd.ne hc (Hole.idx_pos 0),fs_app _ (by simp [node])];rfl

theorem drop_branch (h : Branch 0 (idx 0) d A e y) :
    ∃ v, Body (idx 0) d A v ∧ Step (node 0 y) (node 0 v) := by
  obtain ⟨_,v,hr,ho,hh,hs,hb⟩ := h.drop (isOT_natT _)
  have hd : Drop y v := ⟨h.data.2.1,h.data.2.2,.inl h.small,ho,hh,hs,hb⟩
  exact ⟨v,hr.body,fun h hl ho => hd.up h hl ho⟩

#print axioms Step.close
end Ytosk.Inverse.Badge
