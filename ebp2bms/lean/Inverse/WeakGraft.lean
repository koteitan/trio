import Inverse.WeakRoot

/-! # Inserting an arbitrary certified suffix after a free prefix
Only the final value of the prefix needs to be OT.
-/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Lift (lastIdx)

structure Base (P : Mat) (b : T) : Prop where
  atomic : Atomic P
  tree : Tree P (psi z b z)
  high : High (Snoc.arg P)

theorem base (ha : Atomic P) (hf : Free P) (ht : Certified P) : ∃ b, Base P b := by
  have hs := ht.data.1
  have hn := ht.data.2.1
  unfold Certified at ht
  rw [eval_atomic ha hs hn] at ht
  exact ⟨_,ha,ht,Fixed.high ((sInvX_std' hs).resolve_left hn) hf
    (consistent hs hn)⟩

theorem Base.normal (h : Base P b) : spArg z z (Snoc.arg P) = b :=
  (psi.inj ((eval_atomic h.atomic h.tree.data.1 h.tree.data.2.1).symm.trans h.tree.eval)).2.1

theorem Base.large (h : Base P b) : High b := by
  have ht : Fixed.Tail b := h.normal ▸ Fixed.sp_tail h.high trivial
  have hl := (Fixed.split_tail (isOT_arg h.tree.data.2.2.ot) ht).2
  have hg := split_fst_ge (Om one) b
  rw [hl] at hg
  exact fun q hq => le_of_not_gt (hg q hq)

theorem Base.attach (h : Base P b) (hx : isOT x = true) (hl : head x ≤ Om one) :
    Form (app (Snoc.arg P) x) :=
  (raw_form _).append (.of_ot hx) (fun q hq => hl.trans (h.high q hq))

theorem Base.extend (s : Base P b) (ha : Atomic M) (hs : Std M) (hn : M ≠ SRO)
    (he : Snoc.arg M = app (Snoc.arg P) x)
    (ho : isOT (psi z (app b x) z) = true) : Roots M (psi z (app b x) z) := by
  have hv := root_formula ha hs hn
  rw [he,spArg_app,s.normal,← sp_eq_spArg,Ytosk.sp_fold x b ho] at hv
  rw [← hv]
  exact Forest.atom (consistent hs hn) ha hs hn (by rw [hv];exact ho)


theorem wrap_ot (s : Base P b) (hot : isOT x = true) (hg : x < wrap b x) :
    isOT (wrap b x) = true := by
  have hb := s.tree.data.2.2.ot
  have ha : isOT (app b x) = true := by
    apply isOT_app_of (isOT_arg hb) hot
    intro q hq
    exact le_trans (head_le_of_lt hg) (le_trans (by
      change psi z _ z ≤ psi one z z
      exact (psi_lt_psi.mpr (.inl (z_lt_psi _ _ _))).le) (s.large q hq))
  refine isOT_psi_iff.mpr ⟨rfl, ha, rfl, z_le _, ?_⟩
  intro g hg'
  rw [comps_app] at hg'
  rcases List.mem_append.mp hg' with h | h
  · exact lt_of_lt_of_le (comps_lt hb g h) (le_app_self _ _)
  cases x with
  | z => simp [comps] at h
  | psi a d c =>
    have hh := lt_of_le_of_lt (head_le_self _) hg
    change psi a d z < psi z (app b _) z at hh
    rcases psi_lt_psi.mp hh with h1 | ⟨rfl,h1⟩ | ⟨_,_,h1⟩
    · exact (not_lt_z _ h1).elim
    · exact lt_of_le_of_lt (comps_tail_le hot (le_refl (psi z d z)) g h) h1
    · exact (not_lt_z _ h1).elim

theorem graft_roots (s : Base P b) (ht : Tree M x) (hg : x < wrap b x)
    (hs : Std (graft P M)) (hn : graft P M ≠ SRO) : Roots (graft P M) (wrap b x) := by
  have ho := wrap_ot s ht.data.2.2.ot hg
  have hl : head x ≤ Om one := (head_le_self _).trans (val_lt_Om1 (Tower.val ht)).le
  apply s.extend (atomic s.atomic) hs hn _ ho
  change sumN (terms _) = _
  rw [terms_eq s.atomic s.tree.data.1 s.tree.data.2.1 ht hs hn]
  exact fold (s.attach ht.data.2.2.ot hl)


theorem graft_tree (s : Base P b) (h : Tree M x) {k : Nat} (hk : x ≤ tower b k)
    (hp : Std (graft P M)) (hs : graft P M ≠ SRO) : Tree (graft P M) (wrap b x) := by
  induction h with
  | @node M x f std ne roots kids lt cof ih =>
    have ht : Tree M x := .node f std ne roots kids lt cof
    have hr := graft_roots s ht (growth k hk) hp hs
    by_cases hn : M = []
    · subst M
      rw [← ht.eval]
      change Tree (graft P []) (wrap b z)
      simpa [graft,wrap] using s.tree
    have recstep (n : Nat) := ih n hn (le_trans (lt n hn).le hk)
    by_cases hz : col M (lastIdx M) = (0,0,0)
    · have he := zero_step s.atomic ((sInvX_std' hp).resolve_left hs) hn hz
      have he1 : expand (graft P M) 1 = graft P (expand M 0) := by rw [he]; simp
      have h1 := Std.exp 1 hp
      have h2 := expand_ne_SRO hp 1
      rw [he1] at h1 h2
      have ht' := recstep 0 h1 h2
      have hx : Single (wrap b (f 0)) := ⟨ht'.data.2.2.ot, _, _, rfl⟩
      have es : x = app (f 0) one := by
        have hc := Tower.val (kids 0 hn)
        rw [expand_zero_last hn hz] at hc
        exact val_zero_last hn hz (Tower.val ht) hc (kids 0 hn).data.2.2.ot
      have hc : Ytosk.cof (wrap b x) = .omega := by
        rw [es, wrap, ← app_assoc, cof_succ_arg]
      have hf (n : Nat) : fs (wrap b x) (natT n) = mulT (wrap b (f 0)) n := by
        rw [es, wrap, ← app_assoc, fs_succ_arg]; rfl
      refine .node _ hp hs hr (fun n _ => Lift.copies_tree ht' hx hp he n) ?_ ?_
      · intro n _
        rw [← hf]
        exact (fs_ot_lt hr.ot ⟨isOT_natT n, by rw [hc]; exact ⟨_,rfl⟩⟩).2
      · intro y hy hl
        obtain ⟨j,hj⟩ := fs_cof_omega _ hr.ot hc y hy hl
        rw [hf] at hj
        exact ⟨j,hj.le⟩
    · obtain ⟨_,_,_,_,_,he⟩ := expansion_data s.atomic (Tower.inv ht) hn hz
      refine .node (fun n => wrap b (f n)) hp hs hr ?_ (fun n _ => wrap_lt b (lt n hn)) ?_
      · intro n _
        have h1 := Std.exp n hp
        have h2 := expand_ne_SRO hp n
        rw [he] at h1 h2 ⊢
        exact recstep n h1 h2
      · intro y hy hl
        obtain ⟨hne,ho⟩ := Tower.limit_cof ht hn hz
        obtain ⟨t,hot,hlt,hle⟩ := wrapped_cof roots.ot hne ho hr.ot hy hl
        obtain ⟨n,hv⟩ := cof t hot hlt
        exact ⟨n, le_trans hle (wrap_le b hv)⟩


theorem end_ot (s : Base P b) : isOT (psi z (endArg b) z) = true := by
  have ho := s.tree.data.2.2.ot
  have h1 : isOT (endArg b) = true :=
    isOT_app_of (isOT_arg ho) (by decide : isOT (Om one) = true) s.large
  refine isOT_psi_iff.mpr ⟨rfl,h1,rfl,z_le _,?_⟩
  intro g hg
  rw [endArg,comps_app] at hg
  rcases List.mem_append.mp hg with h|h
  · exact lt_of_lt_of_le (comps_lt ho g h) (le_app_self _ _)
  · have he : g = z := by
      change g ∈ [z,z] at h
      simpa using h
    rw [he,endArg]
    exact lt_of_le_of_lt (z_le b) ((app_lt_app_left_iff b).mpr (z_lt_psi _ _ _) |>
      (fun hh => by rwa [app_z_right] at hh))

theorem diag_arg (s : Base P b) (hs : Std (diag P)) (hn : diag P ≠ SRO) :
    Snoc.arg (diag P) = endArg (Snoc.arg P) := by
  have hi := (sInvX_std' hs).resolve_left hn
  have hp := diag_par s.atomic hi
  have ht : (diag P).take P.length = P := List.take_left
  have he := prefix_terms (diag_boundary s.atomic hi) ht hs hn s.tree.data.1 s.tree.data.2.1
  have hc := consistent hs hn
  have hx := (diag_len P).symm
  have hl : P.length < (diag P).length := by omega
  have hk : children (diag P) 0 = children P 0 ++ [P.length] := by
    have hh := children_split_x hx (mem_children_iff.mpr ⟨hl,hp.1⟩)
    rwa [← children_take,ht] at hh
  have hroot : (valuation (diag P)).v 0 = z := by
    rw [(hc _ (by omega : 0 < (diag P).length)).2,vRhs,if_pos (hi.r01 _ hi.e00)]
  have hlast : cnt (diag P) (valuation (diag P)) 0 P.length = Om one := by
    obtain ⟨ho,hv⟩ := hc _ hl
    rw [vRhs,e1_of_col (lastcol P),e2_of_col (lastcol P),if_neg (by decide),if_pos rfl,hp.2,
      vOpt,hroot,upg,if_pos (by omega)] at hv
    rw [Lift.clean (e2_of_col (lastcol P)),ho,oRhs,hv,children_last_nil hx]
    rfl
  unfold Snoc.arg
  rw [hk,List.map_append,he,List.map_singleton,hlast]
  exact fold (s.attach (x := Om one) (by decide) le_rfl)

theorem diag_kids (s : Base P b) (hs : Std (diag P)) (hn : diag P ≠ SRO) (n : Nat) :
    Tree (expand (diag P) n) (tower b n) := by
  have hi := (sInvX_std' hs).resolve_left hn
  induction n with
  | zero =>
    rw [diag_expand s.atomic hi]
    exact Tree.two (Interval.high_step 0)
  | succ n ih =>
    have h1 := Std.exp (n+1) hs
    have h2 := expand_ne_SRO hs (n+1)
    rw [diag_step s.atomic hi] at h1 h2 ⊢
    exact graft_tree s ih (k := n) le_rfl h1 h2


theorem advance (s : Base P b) (hs : Std (diag P)) (hn : diag P ≠ SRO) :
    Tree (diag P) (psi z (endArg b) z) := by
  have ht := diag_arg s hs hn
  have hot := end_ot s
  have ha := diag_atomic s.atomic
  refine .node (tower b) hs hn (s.extend (x := Om one) ha hs hn ht hot)
    (fun n _ => diag_kids s hs hn n) ?_ ?_
  · intro n _
    cases n with
    | zero => exact z_lt_psi _ _ _
    | succ n =>
      rw [← diag_fs]
      exact (fs_ot_lt hot ⟨isOT_natT n,by rw [diag_cof]; exact ⟨n,rfl⟩⟩).2
  intro y hy hl
  obtain ⟨n,h⟩ := fs_cof_omega _ hot (diag_cof b) _ hy hl
  rw [diag_fs] at h
  exact ⟨_,h.le⟩

#print axioms graft_tree
#print axioms advance
end Ytosk.Inverse.Weak
