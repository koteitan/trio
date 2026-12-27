import Inverse.NormalChange
/-! # A countable limit at the end of a normalized expression -/
namespace Ytosk.Inverse.Normal
open T Levels Forest Graft Relation
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open BMRank (rank)
variable {a x y v b w u t : T} {r k d e i n s : Nat} {A B C L R M N P : Mat} {D : trio.State}

theorem omega_pos (hc : cof x = .omega) (n : Nat) : fs x (natT (n+1)) ≠ z := by
  cases x with
  | z => contradiction
  | psi a b c =>
    cases c with
    | psi => simp [fs]
    | z =>
      rw [fs]
      split
      · subst b
        split
        · subst a; contradiction
        split
        · exact idx_ne _
        simp
      split
      · simp [count_natT,mulT]
      split <;> simp
      split <;> simp

theorem omega_above (ho : isOT x = true) (hc : cof x = .omega) (ht : isOT t = true)
    (hl : t < x) : ∃ j, t < fs x (natT (j+1)) := by
  obtain ⟨j,hj⟩ := fs_cof_omega _ ho hc _ ht hl
  cases j with
  | succ j => exact ⟨_,hj⟩
  | zero =>
    obtain ⟨ha,hb⟩ := omega_ot ho hc 0
    obtain ⟨j,hj'⟩ := fs_cof_omega _ ho hc _ ha hb
    cases j with
    | zero => exact (lt_irrefl _ hj').elim
    | succ j => exact ⟨_,hj.trans hj'⟩

structure Changing (a : T) (d : Nat) (A : Mat) (e : Nat) (x y : T) : Prop where
  pos : 0 < e
  limit : Ytosk.cof y = .omega
  stable : ∀ n, Stable y (fs y (natT (n+1)))
  move : ∀ n {N : Mat}, Tree N (fs x (natT (n+1))) →
    Body a d (A ++ liftBy e N) (fs y (natT (n+1)))

theorem Run.change (h : Run a d L w b) (hd : 0 < d) (ht : Tree M x) (hc : cof x = .omega)
    (ho : isOT (app w x) = true) : Changing a d L d x (app b x) := by
  have hn : x ≠ z := by intro he; rw [he] at hc; contradiction
  have hl := val_lt_Om1 (Tower.val ht)
  refine ⟨hd,by rw [cof_app _ hn,hc],?_,?_⟩
  · intro n
    rw [fs_app _ hn]
    exact stable_ground b hn (omega_pos hc n) hl ((omega_ot ht.data.2.2.ot hc _).2.trans hl)
  intro n N hg
  rw [fs_app _ hn]
  refine ⟨L,w,b,N,_,rfl,rfl,h,hg,?_⟩
  rw [← fs_app _ hn]
  exact (omega_ot ho (by rw [cof_app _ hn,hc]) _).1

theorem Changing.up (hp : Run a d L w b) (h : Changing (idx r) (d+1) A e x y)
    (hf : Frame a w b r y) : Changing a d (L ++ block r d A) e x (feed a b r y) := by
  have hh (n : Nat) := hf.omega h.limit (h.stable n)
  refine ⟨h.pos,(hh 0).1,?_,?_⟩
  · intro n; rw [(hh n).2.2.1]; exact (hh n).2.2.2
  intro n N hg
  rw [(hh n).2.2.1,List.append_assoc,block,List.cons_append]
  exact (hp.join (h.move n hg) (hh n).2.1).body

structure Moving (P : Mat) (b : T) (A : Mat) (e : Nat) (x y : T) : Prop where
  pos : 0 < e
  limit : Ytosk.cof y = .omega
  move : ∀ n {N : Mat}, Tree N (fs x (natT (n+1))) →
    Rep P b (A ++ liftBy e N) (fs y (natT (n+1)))

theorem Changing.root (hf : Outer L w) (h : Changing (idx r) 2 A e x y) (ho : isOT (node r y) = true) :
    Moving P b (P ++ L ++ block r 1 A) e x (wrap (app b w) (node r y)) := by
  have hn : node r y ≠ z := by simp [node]
  have hc : cof (node r y) = .omega := (omega_psi _ h.limit 0).1
  have hc' : cof (app (app b w) (node r y)) = .omega := by rw [cof_app _ hn,hc]
  refine ⟨h.pos,(omega_psi _ hc' 0).1,?_⟩
  intro n N hg
  have hh := (omega_ot ho hc (n+1)).1
  rw [node,(omega_psi _ h.limit _).2] at hh
  rw [wrap,(omega_psi _ hc' _).2,fs_app _ hn,node,(omega_psi _ h.limit _).2,
    List.append_assoc,block,List.cons_append]
  exact hf.last (h.move n hg) hh

theorem Outer.moving (hf : Outer L w) (hc : cof x = .omega) :
    Moving P b (P ++ L) 1 x (wrap (app b w) x) := by
  have hn : x ≠ z := by intro he; rw [he] at hc; contradiction
  have hc' : cof (app (app b w) x) = .omega := by rw [cof_app _ hn,hc]
  refine ⟨by decide,(omega_psi _ hc' 0).1,?_⟩
  intro n N hg
  rw [wrap,(omega_psi _ hc' _).2,fs_app _ hn]
  exact ⟨_,_,_,_,hf,hg,rfl,rfl⟩


/-- Certified and with enough represented smaller states to cover the entire interval. -/
def Solved (P : Mat) (b : T) (D : trio.State) (y : T) : Prop :=
  Tree D.1 y ∧ ∀ E : trio.State, Atomic E.1 → TRIO.seqlex P E.1 → rank E < rank D →
    ∃ B : trio.State, rank E ≤ rank B ∧ rank B < rank D ∧
      ∃ v, Rep P b B.1 v ∧ isOT v = true

theorem solved_of_cover (ht : Tree D.1 y) (hn : D.1 ≠ [])
    (hh : ∀ i, ∃ E : trio.State, rank (trio.step D i) ≤ rank E ∧ rank E < rank D ∧
      ∃ v, Rep P b E.1 v ∧ isOT v = true) : Solved P b D y := by
  refine ⟨ht,?_⟩
  intro E _ _ hl
  rw [BMRank.eqn D hn,Ordinal.lt_iSup_iff] at hl
  obtain ⟨i,hi⟩ := hl
  obtain ⟨B,hb,hb'⟩ := hh i
  exact ⟨B,(Order.lt_succ_iff.mp hi).trans hb,hb'⟩

theorem moving_solved (h : Moving P b A d x y) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) ≠ (0,0,0)) (hd : D.1 = A ++ liftBy d M)
    (hr : Roots D.1 y) (ih : Induct P b D) : Solved P b D y := by
  obtain ⟨hx,hc⟩ := Tower.limit_cof ht hm hz
  have ho := ht.data.2.2.ot
  have hn : D.1 ≠ [] := by
    rw [hd]; exact List.length_pos_iff.mp (by rw [List.length_append,Groups.lift_length]; have := List.length_pos_iff.mpr hm; omega)
  have hs : standard (A ++ liftBy d M) := hd ▸ D.2
  have hh (j : Nat) : ∃ (B E : trio.State), E.1 = A ++ liftBy d B.1 ∧
      rank E < rank D ∧ Tree B.1 (fs x (natT (j+1))) ∧ Rep P b E.1 (fs y (natT (j+1))) ∧
      Tree E.1 (fs y (natT (j+1))) := by
    have hf := omega_ot ho hc (j+1)
    let B := ht.cut.descend _ hf.1 ht.cut.last .refl (hf.2.le.trans_eq ht.eval.symm)
    have hb := ht.path ht.cut.last rfl B.2.1
    rw [val_unique (evaluate_val B.1.2.1 B.1.2.2) B.2.2] at hb
    have hb0 : rank B.1 < rank ht.cut.last := (Woods.tree_lt hb (show Tree ht.cut.last.1 x from ht)).mpr hf.2
    let E : trio.State := ⟨_,Woods.down d h.pos A hs hb0.le⟩
    have he : rank E < rank D := by
      rw [Peel.lex,hd]; exact (Woods.compare _ _).mpr (Peel.lex.mp hb0)
    have hg : Rep P b E.1 (fs y (natT (j+1))) := h.move j hb
    exact ⟨B.1,E,rfl,he,hb,hg,ih E he hg (omega_ot hr.ot h.limit _).1⟩
  have hstep (i : Nat) : ∃ E : trio.State, rank (trio.step D i) < rank E ∧ rank E < rank D ∧
      ∃ v, Rep P b E.1 v ∧ Tree E.1 v ∧ v < y := by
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

#print axioms moving_solved
end Ytosk.Inverse.Normal
