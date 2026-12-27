import Inverse.WeakUpperStrong

/-! # Reading normalized forests above a prefix with an arbitrary raw argument -/
namespace Ytosk.Inverse.Weak.Nodes
open T Levels Forest Graft Relation Normal
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open BMRank (rank)
variable {F : T → T} {a x y v b w u t : T} {r k d e i n s : Nat}
  {A B C L R M N P : Mat} {D E : trio.State}

open Low (part)

theorem small (ha : Atomic P) (hf : Outer L x) (hs : standard (P ++ L))
    (hy : head y ≤ part Lift.W) : head (app x y) ≤ part Lift.W := by
  induction hf generalizing y with
  | nil => exact hy
  | @snoc L R x v r h g _ ih =>
    rw [← List.append_assoc] at hs
    obtain rfl := first_index ha h hs
    have hs' := Sibling.take (i := (P++L).length) hs
    rw [List.take_left] at hs'
    rw [app_assoc]
    exact ih hs' (Low.part_lt g.small).le


theorem record_roots (h : Records 1 M x) (s : Base P b)
    (he : ∀ q ∈ summands (Snoc.arg P), head x ≤ q)
    (hm : M ≠ []) (hs : standard (P ++ M)) (ht : isOT (psi z (app b x) z) = true) :
    Roots (P ++ M) (psi z (app b x) z) := by
  obtain ⟨t,hw⟩ := h.shape
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hv : Window (P++M) 1 P.length M := ⟨by simp,by simp,fun h => by simp at h⟩
  have ha := Seat.start hi s.atomic List.take_left
  have hf : FinitePath (P++M) (valuation (P++M)) 0 := by
    intro q hq
    rw [Nat.eq_zero_of_le_zero hq.le, (consistent hs.1 hs.2 0 (ha.prev.trans_le ha.size)).2,
      vRhs,hi.r01 _ hi.e00,if_pos rfl]; rfl
  obtain ⟨hsuf,hp⟩ := h.read hv ha hi (consistent hs.1 hs.2) hf
  have hb := protect s.atomic hw hi hm (by simpa [Groups.Protected] using hp)
  have hh := prefix_terms hb List.take_left hs.1 hs.2 s.tree.data.1 s.tree.data.2.1
  apply s.extend (hw.atomic s.atomic) hs.1 hs.2 _ ht
  unfold Snoc.arg
  rw [Woods.split_children,List.map_append,hsuf,hh]
  exact Weak.fold ((raw_form _).append (.of_ot h.ot) he)

theorem data (h : Rep P b N t) (s : Base P b) (hl : Low.Large P Lift.W) (hs : standard N)
    (ho : isOT t = true) : Roots N t := by
  obtain ⟨L,x,M,y,hf,ht,rfl,rfl⟩ := h
  have hs' := Sibling.take (i := (P++L).length) hs
  rw [List.take_left] at hs'
  rw [List.append_assoc] at hs ⊢
  rw [wrap,app_assoc] at ho ⊢
  have hr := Before.ground hf.before ht (isOT_app_right (isOT_arg ho))
  by_cases hm : L ++ liftBy 1 M = []
  · obtain ⟨hl,hm⟩ := List.append_eq_nil_iff.mp hm
    have hv := congrArg List.length hm
    rw [Groups.lift_length,List.length_nil] at hv
    have he : y = z := by rw [← ht.eval,List.length_eq_zero_iff.mp hv];rfl
    have hx : x = z := by
      cases hf with
      | nil => rfl
      | snoc => simp [block] at hl
    rw [hl,hm,List.append_nil,List.append_nil,hx,he,app_z_right,app_z_right]
    exact s.tree.data.2.2
  have hy : head y ≤ part Lift.W := (head_le_self _).trans
    ((val_lt_Om1 (Tower.val ht)).le.trans (Low.part_le _))
  exact record_roots hr s (fun q hq => (small s.atomic hf hs' hy).trans (hl _ hq)) hm hs ho

theorem cap_sequence (hd : D.1 = cap A e) (hh : Hole P b A e F)
    (s : Atomic P) (hc : cof t = .big z) (ho : isOT (psi z t z) = true)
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
    have he : expand D.1 1 = A := by rw [hd,hh.expand_cap s hs];simp
    have hr : Rep P b (expand D.1 1) (psi z u z) := he.symm ▸ hfirst
    exact ⟨hr,ih (trio.step D 1) (BMRank.decrease ⟨hn,_,rfl⟩) hr hseed.ot⟩
  | succ n rec =>
    have hr := hnext n rec.2
    rw [hd,← hh.cap_step s hs,← hd] at hr
    exact ⟨hr,ih (trio.step D (n+2)) (BMRank.decrease ⟨hn,_,rfl⟩) hr
      (gamS_ot ho hc (lt_irrefl' _) hseed _)⟩

theorem cap_tree (hd : D.1 = cap A e) (hh : Hole P b A e F)
    (s : Atomic P) (hc : cof t = .big z) (hr : Roots D.1 (psi z t z))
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
      · rw [hd,hh.expand_cap s (hd ▸ D.2)]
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

theorem zero_tree (s : Atomic P) (hl : Lift.W ≤ b) (hf : Outer L x)
    (h : Branch 0 (idx r) 2 A e y) (hd : D.1 = P ++ L ++ block r 1 (A ++ [(e,1,0)]))
    (hr : Roots D.1 (wrap (app b x) (node r y))) (ih : Induct P b D) :
    Tree D.1 (wrap (app b x) (node r y)) ∧
      ∀ i, Rep P b (expand D.1 (i+1)) (evaluate (expand D.1 (i+1))) := by
  obtain ⟨w,hw⟩ := h.full
  obtain ⟨v,hv,hv',hs⟩ := h.root_seed (hl.trans (le_app_self _ _)) hr.ot
  obtain ⟨_,hfull⟩ := hf.full
  obtain ⟨F,hF⟩ := h.hole (P := P) (b := b) (B := P ++ L ++ [(1,r+1,0)])
    (fun h' => ⟨_,by rw [List.append_assoc,List.singleton_append]; exact (Hole.root hfull).child h'⟩)
  have hn : y ≠ z := by intro hy; have := h.data.2.1; rw [hy] at this; contradiction
  have hc := h.data.2.1
  have hc' : cof (app (app b x) (node r y)) = .big z := by
    rw [cof_app _ (by simp [node])]; exact cof_psi_pass hn hc (Hole.idx_pos _)
  apply cap_tree _ hF s hc' hr hs _ _ ih
  · simpa [cap,List.append_assoc,block] using hd
  · rw [List.append_assoc,List.singleton_append]
    exact hf.last hv hv'
  intro j ht
  have he := isOT_diag_seed hr.ot hc' (lt_irrefl' _) hs j
  rw [fs_app _ (by simp [node]),node,fs_psi_pass hn hc (Hole.idx_pos _)] at he
  have hy := isOT_app_right (isOT_arg he)
  have hh := h.fill_zero ht (by cases j <;> simp [gamS]) hy
  rw [gamS,fs_app _ (by simp [node]),node,fs_psi_pass hn hc (Hole.idx_pos _),
    List.append_assoc,List.append_assoc (P++L),List.singleton_append]
  exact hf.last hh hy

theorem leaf (s : Atomic P) (hf : Outer L x)
    (hd : D.1 = P ++ L ++ [(1,1,0)]) (hr : Roots D.1 (wrap (app b x) (node 0 z)))
    (ih : Induct P b D) : Solved P b D (wrap (app b x) (node 0 z)) := by
  obtain ⟨_,hh⟩ := hf.full
  have hc : cof (app (app b x) (node 0 z)) = .big z := by
    rw [cof_app _ (by simp [node]),leaf_cof]; rfl
  have hs : SeedOK z (app (app b x) (node 0 z)) z (wrap b x) := by
    apply seedOK_of_lhd hr.ot hc (lt_irrefl' _) (ot_prefix hr.ot)
    · rw [fs_app _ (by simp [node]),leaf_fs,app_z_right]
    simpa using lhd_app (app b x) (lhd_zero (η := z) (by simp [node] : node 0 z ≠ z))
  have hn : D.1 ≠ [] := by rw [hd];simp
  suffices ht : Tree D.1 (wrap (app b x) (node 0 z)) ∧
      ∀ i, Rep P b (expand D.1 (i+1)) (evaluate (expand D.1 (i+1))) from
    cap_solved hn ht.1 ht.2
  apply cap_tree hd (.root hh) s hc hr hs hf.rep _ ih
  intro j ht
  rw [gamS,fs_app _ (by simp [node]),leaf_fs]
  exact ⟨_,_,_,_,hf,ht,rfl,rfl⟩

theorem positive (s : Atomic P) (hl : Lift.W ≤ b) (hf : Outer L x)
    (h : Body (idx r) 2 R y) (hd : D.1 = P ++ L ++ block r 1 R)
    (hr : Roots D.1 (wrap (app b x) (node r y))) (ih : Induct P b D) :
    Solved P b D (wrap (app b x) (node r y)) := by
  have hs : standard (P ++ L ++ block r 1 R) := hd ▸ D.2
  obtain rfl := first_index s hf hs
  cases h.focus hs with
  | empty => exact leaf s hf hd hr ih
  | @branch k e A y hb hk =>
    obtain rfl : k = 0 := by omega
    obtain ⟨ht,hh⟩ := zero_tree s hl hf hb hd hr ih
    exact cap_solved (by rw [hd];simp [block]) ht hh
  | active hg => exact hg.solved hf hd hr ih
  | changing hc ht hm hz =>
    have hg := hc.root (b := b) (P := P) hf (isOT_app_right (isOT_arg hr.ot))
    apply moving_solved hg ht hm hz _ hr ih
    simpa [block] using hd
  | tip hh => exact hh.solved hf hd hr ih
  | repeating hh => exact hh.solved hf hd hr ih

theorem successor (s : Atomic P) (hf : Outer L x)
    (ht : Tree M y) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (hd : D.1 = P ++ L ++ liftBy 1 M) (hr : Roots D.1 (wrap (app b x) y))
    (ih : Induct P b D) : Solved P b D (wrap (app b x) y) := by
  obtain ⟨_,hw⟩ := hf.full
  have ha := s
  have hn : D.1 ≠ [] := by rw [hd];simp [ha.1]
  have hd' : D.1 = graft (P++L) M := hd
  have hi : SInvX (graft (P++L) M) := hd' ▸ (sInvX_std' D.2.1).resolve_left D.2.2
  have he := Graft.zero_step (hw.word.atomic ha) hi hm hz
  have hx := Groups.successor ht hm hz
  have hc : (trio.step D 1).1 = P ++ L ++ liftBy 1 (expand M 1) := by
    change expand D.1 _ = _
    rw [hd,Woods.single _ _ hm]
  have hh : D.1 = (trio.step D 1).1 ++ [(1,0,0)] := by
    have := List.length_pos_iff.mpr hm
    have he : M[M.length-1] = (0,0,0) := by
      simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
    have he' : M = expand M 1 ++ [(0,0,0)] := by
      rw [expand_one,← he,List.take_append_getElem,show M.length-1+1 = M.length by omega,
        List.take_length]
    rw [hd,hc]
    conv_lhs => rw [he']
    simp [lift_shift,TRIO.shiftr01,List.append_assoc]
  let t := wrap (app b x) (evaluate (expand M 1))
  have hp : Rep P b (trio.step D 1).1 t :=
    ⟨_,_,_,_,hf,(ht.child hm 1).1,hc,rfl⟩
  have hl : rank (trio.step D 1) < rank D := BMRank.decrease ⟨hn,_,rfl⟩
  rw [hx,wrap,← app_assoc] at hr ⊢
  have ho : isOT t = true := ot_prefix hr.ot
  constructor
  · have hv := ih _ hl hp ho
    rw [hc] at hv
    apply Woods.by_fs D.2 hr (cof_succ_arg _ _)
    intro n
    rw [hd,fs_succ_arg]
    have ht' : Tree (graft (P++L) (expand M 0)) t := by
      rw [expand_zero_last hm hz]
      rw [expand_zero_last hm hz] at hv
      exact hv
    exact Lift.copies_tree ht' ⟨ho,_,_,rfl⟩ (hd' ▸ D.2.1) he n
  intro E ha' _ hlt
  refine ⟨trio.step D 1,?_,hl,_,hp,ho⟩
  have he := Peel.lex.mp hlt
  rw [hh] at he
  rcases Snoc.no_gap ha' (by rw [hc];simp [ha.1]) he with he|he
  · rw [show E = trio.step D 1 from Subtype.ext he]
  exact (Peel.lex.mpr he).le

theorem resolve (s : Base P b) (hp : Low.Large P Lift.W) (hl : Lift.W ≤ b)
    (h : Rep P b D.1 t) (ho : isOT t = true) : Solved P b D t := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing t with
  | h D rec =>
    have ih : Induct P b D := fun E he _ hg hx => (rec E (BMRank.rank_lt_iff.mp he) hg hx).1
    have hr := data h s hp D.2 ho
    obtain ⟨L,x,M,y,hf,ht,hd,rfl⟩ := h
    by_cases hm : M = []
    · subst M
      have he : y = z := by rw [← ht.eval];rfl
      rw [lift_nil,List.append_nil] at hd
      rw [he,wrap,app_z_right] at hr ⊢
      cases hf with
      | nil =>
        rw [List.append_nil] at hd
        rw [app_z_right]
        refine ⟨hd.symm ▸ s.tree,?_⟩
        intro E _ hp he
        have hx := Peel.lex.mp he
        rw [hd] at hx
        exact (seqlex_irrefl _ (TRIO.seqlex_trans hp hx)).elim
      | snoc hf g _ =>
        rw [← List.append_assoc] at hd
        rw [← app_assoc] at hr ⊢
        exact positive s.atomic hl hf g hd hr ih
    by_cases hz : col M (M.length-1) = (0,0,0)
    · exact successor s.atomic hf ht hm hz hd hr ih
    exact moving_solved (hf.moving (Tower.limit_cof ht hm hz).2) ht hm hz hd hr ih


#print axioms data
#print axioms resolve
end Ytosk.Inverse.Weak.Nodes
