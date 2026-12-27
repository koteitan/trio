import Inverse.NormalBranch

/-! # Filling a branch by one term at the preceding finite index -/
namespace Ytosk.Inverse.Normal
open T Levels Forest
open Groups (liftBy lift_shift)
variable {a x y v b w u t : T} {r k d e n : Nat} {A L R M : Mat}

theorem leaf_lt (k : Nat) (v : T) : node k v < node (k+1) z :=
  psi_lt_om_iff.mpr (show idx k < idx (k+1) by rw [idx_succ (k+1)]; exact lt_succ_self _)

theorem leaf_replace (h : isOT (app b (node (k+1) z)) = true) (ho : isOT (node k v) = true) :
    isOT (app b (node k v)) = true :=
  isOT_app_of (isOT_app_left h) ho (fun _ hq => (leaf_lt _ _).le.trans (summand_ge_of_app h hq))

theorem split_under (h : isOT (app b (node (k+1) z)) = true)
    (hp : isOT (psi (idx k) (app b (node k v)) z) = true) (hl : b < v) :
    hiP (idx k) v = b ∧ loP (idx k) v ≠ z := by
  have hv : v < app b (node k v) := by
    apply comps_lt hp
    rw [comps_app]; apply List.mem_append_right
    simp [node,comps]
    exact Bool.eq_false_iff.mpr (lt_irrefl' _)
  obtain ⟨c,hc,hz,hle⟩ := between_app (A := b) (x := z) (by simpa using hl) hv.le
  have he : split v (Om (succ (idx k))) = (b,c) := by
    rw [hc]
    apply split_app_of
    · intro q hq
      have hh : node (k+1) z ≤ q := summand_ge_of_app h hq
      rw [node,idx_succ (k+1)] at hh
      exact hh.not_gt
    right
    have hh := (head_le_self _).trans hle
    have hu := hh.trans_lt (leaf_lt _ _)
    rw [node,idx_succ (k+1)] at hu
    exact hu
  exact ⟨congrArg Prod.fst he,by change (split v (Om (succ (idx k)))).2 ≠ z; rw [he];exact hz.ne'⟩

theorem Frame.insert (h : Frame a x b (k+1) z) (ha : idx k ≤ a)
    (ho : isOT (node k v) = true) (hp : isOT (psi a (app b (node k v)) z) = true) :
    Frame a x b k v ∧ feed a b k v = app b (node k v) := by
  have hc := leaf_replace h.ordered ho
  have hh : b < v → Om a < node k v → hiP (idx k) v = b ∧ loP (idx k) v ≠ z := by
    intro hv hu
    rcases ha.eq_or_lt with rfl|ha
    · exact split_under h.ordered hp hv
    exact (hu.asymm (psi_lt_om_iff.mpr ha)).elim
  have he : feed a b k v = app b (node k v) := step_append ho hc hh
  refine ⟨⟨ho,by rw [he];exact hp,leaf_replace h.raw ho,hc,fun _ => hh,?_⟩,he⟩
  rintro rfl hv hu _
  exact hh hv hu

/-- An entire copy beginning at the row-one parent. -/
def Piece (k d : Nat) (M : Mat) (v : T) : Prop :=
  ∃ L x, M = (d,k+1,0)::L ∧ Run (idx k) (d+1) L x v ∧ isOT (node k v) = true

theorem Piece.ot (h : Piece k d M v) : isOT (node k v) = true := by
  obtain ⟨_,_,_,_,ho⟩ := h; exact ho

theorem Branch.fill (h : Branch (k+1) a d A e y) (ha : idx k ≤ a) (hg : Piece k e M v)
    (hp : isOT (psi a (fs y (node k v)) z) = true) :
    ∃ x, Run a d (A ++ M) x (fs y (node k v)) := by
  have hv : Valid (node (k+1) z) (node k v) := by
    refine ⟨hg.ot,?_⟩
    rw [leaf_cof]; simpa only [node,← idx_succ] using leaf_lt k v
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

#print axioms Branch.fill
end Ytosk.Inverse.Normal
