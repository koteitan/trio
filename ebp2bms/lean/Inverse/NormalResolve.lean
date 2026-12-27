import Inverse.NormalFocus
/-! # The inverse on all represented forests with normalized internal nodes -/
namespace Ytosk.Inverse.Normal
open T Levels Forest Graft Relation
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open BMRank (rank)
variable {a x y v b w u t : T} {r k d e i n s : Nat} {A B C L R M N P : Mat} {D E : trio.State}

theorem first_index (hp : Atomic P) (hf : Outer L x)
    (hs : standard (P ++ L ++ block r 1 R)) : r = 0 := by
  obtain ⟨_,hw⟩ := hf.full
  have ha := hw.word.atomic hp
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hb := Seat.start hi ha List.take_left
  have hc : col (P ++ L ++ block r 1 R) (P++L).length = (1,r+1,0) :=
    Blocks.col_right _ (block r 1 R) 0
  have hh := hi.r1s _ _ (hb.parent (e0_of_col hc))
  rw [e1_of_col hc,hi.r01 _ hi.e00] at hh;omega

theorem Outer.positive (s : After.Base P b) (hl : Lift.W ≤ b) (hf : Outer L x)
    (h : Body (idx r) 2 R y) (hd : D.1 = P ++ L ++ block r 1 R)
    (hr : Roots D.1 (wrap (app b x) (node r y))) (ih : Induct P b D) :
    Solved P b D (wrap (app b x) (node r y)) := by
  have hs : standard (P ++ L ++ block r 1 R) := hd ▸ D.2
  obtain rfl := first_index s.seed.atomic hf hs
  cases h.focus hs with
  | empty => exact hf.leaf s hd hr ih
  | @branch k e A y hb hk =>
    obtain rfl : k = 0 := by omega
    obtain ⟨ht,hh⟩ := zero_tree s hl hf hb hd hr.ot ih
    exact cap_solved (by rw [hd];simp [block]) ht hh
  | active hg => exact hg.solved hf hd hr ih
  | changing hc ht hm hz =>
    have hg := hc.root (b := b) (P := P) hf (isOT_app_right (isOT_arg hr.ot))
    apply moving_solved hg ht hm hz _ hr ih
    simpa [block] using hd
  | tip hh => exact hh.solved hf hd hr ih
  | repeating hh => exact hh.solved hf hd hr ih

theorem Outer.succ (s : After.Base P b) (hf : Outer L x)
    (ht : Tree M y) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (hd : D.1 = P ++ L ++ liftBy 1 M) (hr : Roots D.1 (wrap (app b x) y))
    (ih : Induct P b D) : Solved P b D (wrap (app b x) y) := by
  obtain ⟨_,hw⟩ := hf.full
  have ha := s.seed.atomic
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

theorem resolve (s : After.Base P b) (hl : Lift.W ≤ b)
    (h : Rep P b D.1 t) (ho : isOT t = true) : Solved P b D t := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing t with
  | h D rec =>
    have ih : Induct P b D := fun E he _ hg hx => (rec E (BMRank.rank_lt_iff.mp he) hg hx).1
    have hr := (h.data s D.2 ho).2.2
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
        refine ⟨hd.symm ▸ s.seed.tree,?_⟩
        intro E _ hp he
        have hx := Peel.lex.mp he
        rw [hd] at hx
        exact (seqlex_irrefl _ (TRIO.seqlex_trans hp hx)).elim
      | snoc hf g _ =>
        rw [← List.append_assoc] at hd
        rw [← app_assoc] at hr ⊢
        exact hf.positive s hl g hd hr ih
    by_cases hz : col M (M.length-1) = (0,0,0)
    · exact hf.succ s ht hm hz hd hr ih
    exact moving_solved (hf.moving (Tower.limit_cof ht hm hz).2) ht hm hz hd hr ih

theorem exhaust (s : After.Base P b) (hl : Lift.W ≤ b)
    (h : Rep P b D.1 t) (ho : isOT t = true)
    (ha : Atomic E.1) (hp : TRIO.seqlex P E.1) (he : rank E ≤ rank D) :
    Rep P b E.1 (evaluate E.1) ∧ isOT (evaluate E.1) = true := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing t with
  | h D rec =>
    obtain ⟨ht,hc⟩ := resolve s hl h ho
    rcases he.eq_or_lt with h'|h'
    · rw [Common.injective h',ht.eval];exact ⟨h,ho⟩
    obtain ⟨B,hb,hh,v,hv,hv'⟩ := hc E ha hp h'
    exact rec B (BMRank.rank_lt_iff.mp hh) hv hv' hb

theorem range (s : After.Base P b) (hl : Lift.W ≤ b)
    (h : Rep P b D.1 t) (ho : isOT t = true) : Low.Range P D.1 := by
  intro E hc hp he
  obtain ⟨hr,hv⟩ := exhaust s hl h ho hc.1 hp (Criterion.lex_le he)
  exact ⟨(resolve s hl hr hv).1,(hr.data s E.2 hv).2.1⟩

#print axioms resolve
#print axioms range
end Ytosk.Inverse.Normal
