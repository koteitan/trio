import Inverse.BadgeSeed

/-! # Induction principles parameterized by the representation of a matrix -/
namespace Ytosk.Inverse.Scheme
open T Levels Forest Graft Relation
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open BMRank (rank)
open Normal (Body Piece block empty_tree many)
variable {F : T → T} {a x y v b w u t : T} {r k d e i n s : Nat} {A B C L R M N P : Mat} {D E : trio.State}

open Normal (omega_above omega_ot)
open Badge (Located)
variable {H : Mat → T → Prop}
def Induct (H : Mat → T → Prop) (D : trio.State) :=
  ∀ E : trio.State, rank E < rank D → ∀ {u : T}, H E.1 u → isOT u = true → Tree E.1 u

structure Moving (H : Mat → T → Prop) (A : Mat) (e : Nat) (x y : T) : Prop where
  pos : 0 < e
  limit : Ytosk.cof y = .omega
  move : ∀ n {N : Mat}, Tree N (fs x (natT (n+1))) →
    H (A ++ liftBy e N) (fs y (natT (n+1)))

/-- Certified and with enough represented smaller states to cover the entire interval. -/
def Solved (P : Mat) (H : Mat → T → Prop) (D : trio.State) (y : T) : Prop :=
  Tree D.1 y ∧ ∀ E : trio.State, Atomic E.1 → TRIO.seqlex P E.1 → rank E < rank D →
    ∃ B : trio.State, rank E ≤ rank B ∧ rank B < rank D ∧
      ∃ v, H B.1 v ∧ isOT v = true

theorem solved_of_cover (ht : Tree D.1 y) (hn : D.1 ≠ [])
    (hh : ∀ i, ∃ E : trio.State, rank (trio.step D i) ≤ rank E ∧ rank E < rank D ∧
      ∃ v, H E.1 v ∧ isOT v = true) : Solved P H D y := by
  refine ⟨ht,?_⟩
  intro E _ _ hl
  rw [BMRank.eqn D hn,Ordinal.lt_iSup_iff] at hl
  obtain ⟨i,hi⟩ := hl
  obtain ⟨B,hb,hb'⟩ := hh i
  exact ⟨B,(Order.lt_succ_iff.mp hi).trans hb,hb'⟩

theorem moving_solved (h : Moving H A d x y) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) ≠ (0,0,0)) (hd : D.1 = A ++ liftBy d M)
    (hr : Roots D.1 y) (ih : Induct H D) : Solved P H D y := by
  obtain ⟨hx,hc⟩ := Tower.limit_cof ht hm hz
  have ho := ht.data.2.2.ot
  have hn : D.1 ≠ [] := by
    rw [hd]; exact List.length_pos_iff.mp (by rw [List.length_append,Groups.lift_length]; have := List.length_pos_iff.mpr hm; omega)
  have hs : standard (A ++ liftBy d M) := hd ▸ D.2
  have hh (j : Nat) : ∃ (B E : trio.State), E.1 = A ++ liftBy d B.1 ∧
      rank E < rank D ∧ Tree B.1 (fs x (natT (j+1))) ∧ H E.1 (fs y (natT (j+1))) ∧
      Tree E.1 (fs y (natT (j+1))) := by
    have hf := omega_ot ho hc (j+1)
    let B := ht.cut.descend _ hf.1 ht.cut.last .refl (hf.2.le.trans_eq ht.eval.symm)
    have hb := ht.path ht.cut.last rfl B.2.1
    rw [val_unique (evaluate_val B.1.2.1 B.1.2.2) B.2.2] at hb
    have hb0 : rank B.1 < rank ht.cut.last := (Woods.tree_lt hb (show Tree ht.cut.last.1 x from ht)).mpr hf.2
    let E : trio.State := ⟨_,Woods.down d h.pos A hs hb0.le⟩
    have he : rank E < rank D := by
      rw [Peel.lex,hd]; exact (Woods.compare _ _).mpr (Peel.lex.mp hb0)
    have hg : H E.1 (fs y (natT (j+1))) := h.move j hb
    exact ⟨B.1,E,rfl,he,hb,hg,ih E he hg (omega_ot hr.ot h.limit _).1⟩
  have hstep (i : Nat) : ∃ E : trio.State, rank (trio.step D i) < rank E ∧ rank E < rank D ∧
      ∃ v, H E.1 v ∧ Tree E.1 v ∧ v < y := by
    obtain ⟨hi,hi'⟩ := ht.child hm i
    obtain ⟨j,hj⟩ := omega_above ho hc hi.data.2.2.ot hi'
    obtain ⟨B,E,he,he',hb,hg,ht'⟩ := hh j
    refine ⟨E,?_,he',_,hg,ht',(omega_ot hr.ot h.limit _).2⟩
    rw [Peel.lex,he]
    change TRIO.seqlex (expand D.1 i) _
    rw [hd]
    have hv := Peel.move ht.cut.last hm hz
    have hd' := h.pos
    cases d with
    | zero => omega
    | succ d =>
      rw [(Woods.move d A (M := M) hv i).2,Woods.compare]
      exact Peel.lex.mp ((Woods.tree_lt (D := trio.step ht.cut.last i) hi hb).mpr hj)
  apply solved_of_cover _ hn
  · intro i
    obtain ⟨E,hi,he,v,hg,ht',_⟩ := hstep i
    exact ⟨E,hi.le,he,v,hg,ht'.data.2.2.ot⟩
  apply Woods.cofinal_tree hn hr
  · intro i
    obtain ⟨E,hi,he,v,_,ht',hv⟩ := hstep i
    exact ⟨E,hi,he,v,ht',hv⟩
  intro t ht' hlt
  obtain ⟨j,hj⟩ := omega_above hr.ot h.limit ht' hlt
  obtain ⟨_,E,_,he,_,_,hg⟩ := hh j
  exact ⟨E,he,_,hg,hj⟩

theorem solved_seq (hn : D.1 ≠ []) (hr : Roots D.1 y) (hc : cof y = .omega)
    (h : ∀ n, ∃ t, H (expand D.1 (n+2)) t ∧ isOT t = true ∧
      fs y (natT n) ≤ t ∧ t < y) (ih : Induct H D) : Solved P H D y := by
  have hh (n : Nat) : ∃ t, Tree (trio.step D (n+2)).1 t ∧ fs y (natT n) ≤ t ∧ t < y := by
    obtain ⟨t,ht,ho,hl⟩ := h n
    exact ⟨t,ih (trio.step D (n+2)) (BMRank.decrease ⟨hn,_,rfl⟩) ht ho,hl⟩
  apply solved_of_cover _ hn
  · intro n
    obtain ⟨v,hv,ho,_⟩ := h n
    exact ⟨trio.step D (n+2),BMRank.le (expansion_reach D (by omega)),
      BMRank.decrease ⟨hn,_,rfl⟩,v,hv,ho⟩
  have hd (n : Nat) : Certified (trio.step D n).1 ∧ evaluate (trio.step D n).1 < y := by
    obtain ⟨t,ht,_,hl⟩ := hh n
    have hx := expansion_reach D (by omega : n ≤ n+2)
    have hg := ht.path _ rfl hx
    refine ⟨hg,?_⟩
    rcases reflTransGen_iff_eq_or_transGen.mp hx with he|he
    · rw [← he,ht.eval];exact hl
    exact ((Woods.tree_lt hg ht).mp (BMRank.rank_lt_iff.mpr he)).trans hl
  refine .node (fun n => evaluate (trio.step D n).1) D.2.1 D.2.2 hr
    (fun n _ => (hd n).1) (fun n _ => (hd n).2) ?_
  intro t ht hl
  obtain ⟨n,hn⟩ := fs_cof_omega _ hr.ot hc _ ht hl
  obtain ⟨v,hv,hh,_⟩ := hh n
  exact ⟨n+2,hn.le.trans (hh.trans_eq hv.eval.symm)⟩

theorem cap_solved (hn : D.1 ≠ []) (ht : Tree D.1 y)
    (h : ∀ i, H (expand D.1 (i+1)) (evaluate (expand D.1 (i+1)))) :
    Solved P H D y := by
  apply solved_of_cover ht hn
  intro n
  exact ⟨trio.step D (n+1),BMRank.le (expansion_reach D (by omega)),
    BMRank.decrease ⟨hn,_,rfl⟩,_,h _,(ht.child hn _).1.data.2.2.ot⟩

theorem cap_sequence (hd : D.1 = cap A e) (hh : Located A e)
    (hc : cof t = .big z) (ho : isOT (psi z t z) = true)
    (hseed : SeedOK z t z (psi z u z)) (hfirst : H A (psi z u z))
    (hnext : ∀ j, Tree (expand D.1 (j+1)) (gamS z t (psi z u z) j) →
      H (A ++ liftBy e (expand D.1 (j+1))) (gamS z t (psi z u z) (j+1)))
    (ih : Induct H D) :
    ∀ n, H (expand D.1 (n+1)) (gamS z t (psi z u z) n) ∧
      Tree (expand D.1 (n+1)) (gamS z t (psi z u z) n) := by
  have hs : standard (cap A e) := hd ▸ D.2
  have hn : D.1 ≠ [] := by rw [hd]; simp [cap]
  intro n
  induction n with
  | zero =>
    have he : expand D.1 1 = A := by rw [hd,hh.expand_cap hs];simp
    have hr : H (expand D.1 1) (psi z u z) := he.symm ▸ hfirst
    exact ⟨hr,ih (trio.step D 1) (BMRank.decrease ⟨hn,_,rfl⟩) hr hseed.ot⟩
  | succ n rec =>
    have hr := hnext n rec.2
    rw [hd,← hh.cap_step hs,← hd] at hr
    exact ⟨hr,ih (trio.step D (n+2)) (BMRank.decrease ⟨hn,_,rfl⟩) hr
      (gamS_ot ho hc (lt_irrefl' _) hseed _)⟩

theorem cap_tree (hd : D.1 = cap A e) (hh : Located A e)
    (hc : cof t = .big z) (hr : Roots D.1 (psi z t z))
    (hseed : SeedOK z t z (psi z u z)) (hfirst : H A (psi z u z))
    (hnext : ∀ j, Tree (expand D.1 (j+1)) (gamS z t (psi z u z) j) →
      H (A ++ liftBy e (expand D.1 (j+1))) (gamS z t (psi z u z) (j+1)))
    (ih : Induct H D) :
    Tree D.1 (psi z t z) ∧ ∀ i, H (expand D.1 (i+1)) (evaluate (expand D.1 (i+1))) := by
  have ho := hr.ot
  have hx := cap_sequence hd hh hc ho hseed hfirst hnext ih
  have hn : t ≠ z := by intro he; rw [he] at hc; contradiction
  have hdiag : DiagAt z t z (psi z t z) := .here hn hc (lt_irrefl' _)
  constructor
  · let f : Nat → T := fun n => match n with
      | 0 => z
      | j+1 => gamS z t (psi z u z) j
    refine .node f D.2.1 D.2.2 hr ?_ ?_ ?_
    · rintro (_|n) _
      · rw [hd,hh.expand_cap (hd ▸ D.2)]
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



theorem solve_cap (hd : D.1 = cap A e) (hh : Located A e) (hg : Badge.Slot P b B d F)
    (hl : Lift.W ≤ b) (hr : Roots D.1 (F (node 0 y))) (h : Badge.Step (node 0 y) v)
    (hfirst : H A (F v))
    (hnext : ∀ {N x}, Tree N x → x ≠ z → isOT (F (fs (node 0 y) x)) = true →
      H (A ++ liftBy e N) (F (fs (node 0 y) x)))
    (ih : Induct H D) : Solved P H D (F (node 0 y)) := by
  obtain ⟨t,w,he,he',hc,hs,hfs⟩ := h.close hg hl hr.ot
  rw [he] at hr ⊢
  rw [he'] at hfirst
  obtain ⟨ht,hq⟩ := cap_tree hd hh hc hr hs hfirst (by
    intro j ht
    have ho := isOT_diag_seed hr.ot hc (lt_irrefl' _) hs j
    rw [gamS,hfs]
    rw [hfs] at ho
    exact hnext ht (by cases j <;>simp [gamS]) ho) ih
  exact cap_solved (by rw [hd];simp [cap]) ht hq

#print axioms moving_solved
#print axioms solve_cap
end Ytosk.Inverse.Scheme
