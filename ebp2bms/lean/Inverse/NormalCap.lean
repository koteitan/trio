import Inverse.NormalOuter
/-! # The diagonal whose copies start at column zero -/
namespace Ytosk.Inverse.Normal
open T Levels Forest Graft Relation
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open BMRank (rank)
variable {F : T → T} {a x y v b w u t : T} {r k d e i n s : Nat} {A B C L R M N P : Mat} {D : trio.State}

theorem Branch.hole (h : Branch k a d A e y)
    (g : ∀ {L : Mat} {x : T}, Full d L x → ∃ F, Hole P b (B++L) d F) :
    ∃ F, Hole P b (B++A) e F := by
  induction h generalizing B with
  | leaf hp _ =>
    obtain ⟨_,hw⟩ := hp.positive
    exact g hw
  | @up a x b y i e r L R hp _ hl hf ih =>
    obtain ⟨_,hw⟩ := hp.positive
    obtain ⟨_,hh⟩ := g hw
    rw [← List.append_assoc,← List.singleton_append,← List.append_assoc]
    apply ih
    intro M v hv
    rw [List.append_assoc,List.singleton_append]
    exact ⟨_,hh.child hv⟩

theorem Branch.small (h : Branch k a d A e y) : y < Lift.W := by
  obtain ⟨_,hr⟩ := h.full
  exact hr.small

theorem root_frame (hl : y < b) (ho : isOT (wrap b (node r y)) = true) :
    Frame z b b r y ∧ feed z b r y = app b (node r y) := by
  have hh := isOT_arg ho
  have ht := isOT_app_right hh
  have he : feed z b r y = app b (node r y) :=
    step_append ht hh (fun h => (hl.asymm h).elim)
  refine ⟨⟨ht,by rw [he];exact ho,hh,hh,fun _ h => (hl.asymm h).elim,?_⟩,he⟩
  intro hz
  rw [hz] at hl
  exact (not_lt_z _ hl).elim

theorem Branch.root_seed (h : Branch 0 (idx r) 2 A e y) (hl : Lift.W ≤ b)
    (ho : isOT (wrap b (node r y)) = true) :
    ∃ v, Body (idx r) 2 A v ∧ isOT (node r v) = true ∧
      SeedOK z (app b (node r y)) z (wrap b (node r v)) := by
  obtain ⟨hf,he⟩ := root_frame (h.small.trans_le hl) ho
  obtain ⟨w,v,hr,hv,hh,hs,hb⟩ := h.drop (isOT_natT _)
  obtain ⟨hf',hh',_⟩ := hf.drop rfl hv hh hs
  have hn : y ≠ z := fun hy => not_lt_z _ (hy ▸ hh.1)
  have hc := h.data.2.1
  have hu := hf.bound hn hc (Hole.idx_pos _) h.data.2.2 hv hb
  have he' := hf'.append (.inl (show b ≠ z from (z_le _).trans_lt (h.small.trans_le hl) |>.ne'))
  have hv' := hf'.parent
  rw [he'] at hv'
  rw [he,he'] at hh' hu
  have hx : cof (app b (node r y)) = .big z := by
    rw [cof_app _ (by simp [node])];exact cof_psi_pass hn hc (Hole.idx_pos _)
  exact ⟨v,hr.body,hv,seedOK_of_lhd ho hx (lt_irrefl' _) hv' hu hh'⟩

theorem cap_sequence (hd : D.1 = cap A e) (hh : Hole P b A e F)
    (s : After.Base P b) (hc : cof t = .big z) (ho : isOT (psi z t z) = true)
    (hseed : SeedOK z t z (psi z u z)) (hfirst : Rep P b A (psi z u z))
    (hnext : ∀ j, Tree (expand D.1 (j+1)) (gamS z t (psi z u z) j) →
      Rep P b (A ++ liftBy e (expand D.1 (j+1))) (gamS z t (psi z u z) (j+1)))
    (ih : Induct P b D) :
    ∀ n, Rep P b (expand D.1 (n+1)) (gamS z t (psi z u z) n) ∧
      Tree (expand D.1 (n+1)) (gamS z t (psi z u z) n) := by
  have hs : standard (cap A e) := hd ▸ D.2
  have hn : D.1 ≠ [] := by rw [hd]; simp [cap]
  intro n
  induction n with
  | zero =>
    have he : expand D.1 1 = A := by rw [hd,hh.expand_cap s.seed.atomic hs];simp
    have hr : Rep P b (expand D.1 1) (psi z u z) := he.symm ▸ hfirst
    exact ⟨hr,ih (trio.step D 1) (BMRank.decrease ⟨hn,_,rfl⟩) hr hseed.ot⟩
  | succ n rec =>
    have hr := hnext n rec.2
    rw [hd,← hh.cap_step s.seed.atomic hs,← hd] at hr
    exact ⟨hr,ih (trio.step D (n+2)) (BMRank.decrease ⟨hn,_,rfl⟩) hr
      (gamS_ot ho hc (lt_irrefl' _) hseed _)⟩

theorem cap_tree (hd : D.1 = cap A e) (hh : Hole P b A e F)
    (s : After.Base P b) (hc : cof t = .big z) (hr : Roots D.1 (psi z t z))
    (hseed : SeedOK z t z (psi z u z)) (hfirst : Rep P b A (psi z u z))
    (hnext : ∀ j, Tree (expand D.1 (j+1)) (gamS z t (psi z u z) j) →
      Rep P b (A ++ liftBy e (expand D.1 (j+1))) (gamS z t (psi z u z) (j+1)))
    (ih : Induct P b D) :
    Tree D.1 (psi z t z) ∧ ∀ i, Rep P b (expand D.1 (i+1)) (evaluate (expand D.1 (i+1))) := by
  have ho := hr.ot
  have hx := cap_sequence hd hh s hc ho hseed hfirst hnext ih
  have hn : t ≠ z := by intro he; rw [he] at hc; contradiction
  have hdiag : DiagAt z t z (psi z t z) := .here hn hc (lt_irrefl' _)
  constructor
  · let f : Nat → T := fun n => match n with
      | 0 => z
      | j+1 => gamS z t (psi z u z) j
    refine .node f D.2.1 D.2.2 hr ?_ ?_ ?_
    · rintro (_|n) _
      · rw [hd,hh.expand_cap s.seed.atomic (hd ▸ D.2)]
        exact empty_tree
      exact (hx n).2
    · rintro (_|n) _
      · exact z_lt_psi _ _ _
      have hv := (lhd_diag_seed ho hc (lt_irrefl' _) hseed n).1
      exact (gamS_mono ho hc (lt_irrefl' _) hseed n).trans hv
    intro v hv hl
    obtain ⟨i,hi⟩ := fs_cof_omega _ ho hdiag.cof_omega _ hv hl
    have hh' := hdiag.fs_le_fsD (Interval.gam_lower hc (psi z u z) (le_refl i))
    rw [fsD_here hn hc] at hh'
    exact ⟨i+2,hi.le.trans hh'⟩
  intro i; rw [(hx i).2.eval];exact (hx i).1

theorem zero_tree (s : After.Base P b) (hl : Lift.W ≤ b) (hf : Outer L x)
    (h : Branch 0 (idx r) 2 A e y) (hd : D.1 = P ++ L ++ block r 1 (A ++ [(e,1,0)]))
    (ho : isOT (wrap (app b x) (node r y)) = true) (ih : Induct P b D) :
    Tree D.1 (wrap (app b x) (node r y)) ∧
      ∀ i, Rep P b (expand D.1 (i+1)) (evaluate (expand D.1 (i+1))) := by
  obtain ⟨w,hw⟩ := h.full
  have hr : Rep P b D.1 (wrap (app b x) (node r y)) := by
    rw [hd]; exact hf.last hw.body h.data.1
  obtain ⟨v,hv,hv',hs⟩ := h.root_seed (hl.trans (le_app_self _ _)) ho
  obtain ⟨_,hfull⟩ := hf.full
  obtain ⟨F,hF⟩ := h.hole (P := P) (b := b) (B := P ++ L ++ [(1,r+1,0)])
    (fun h' => ⟨_,by rw [List.append_assoc,List.singleton_append]; exact (Hole.root hfull).child h'⟩)
  have hn : y ≠ z := by intro hy; have := h.data.2.1; rw [hy] at this; contradiction
  have hc := h.data.2.1
  have hc' : cof (app (app b x) (node r y)) = .big z := by
    rw [cof_app _ (by simp [node])]; exact cof_psi_pass hn hc (Hole.idx_pos _)
  apply cap_tree _ hF s hc' (hr.data s D.2 ho).2.2 hs _ _ ih
  · simpa [cap,List.append_assoc,block] using hd
  · rw [List.append_assoc,List.singleton_append]
    exact hf.last hv hv'
  intro j ht
  have he := isOT_diag_seed ho hc' (lt_irrefl' _) hs j
  rw [fs_app _ (by simp [node]),node,fs_psi_pass hn hc (Hole.idx_pos _)] at he
  have hy := isOT_app_right (isOT_arg he)
  have hh := h.fill_zero ht (by cases j <;> simp [gamS]) hy
  rw [gamS,fs_app _ (by simp [node]),node,fs_psi_pass hn hc (Hole.idx_pos _),
    List.append_assoc,List.append_assoc (P++L),List.singleton_append]
  exact hf.last hh hy

#print axioms zero_tree
end Ytosk.Inverse.Normal
