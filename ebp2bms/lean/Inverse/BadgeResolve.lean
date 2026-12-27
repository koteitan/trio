import Inverse.BadgeCases
/-! # The entire inverse on the interval below a represented marked forest -/
namespace Ytosk.Inverse.Badge
open T Levels Forest Graft Relation
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open BMRank (rank)
open Normal (Body Piece block empty_tree many)
variable {F : T → T} {a x y v b w u t : T} {r k d e i n s : Nat} {A B C L R M N P : Mat} {D E : trio.State}
open Normal (omega_psi omega_ot)
open Scheme (Solved Induct solved_seq moving_solved solve_cap)


theorem Slot.follow (h : Slot P b A d F) (hf : Row d L x) :
    Slot P b (A++L) d (fun y => F (app x y)) := by
  cases h with
  | root hg =>
    rw [List.append_assoc]
    convert Slot.root (P := P) (b := b) (hg.append hf) using 1
    funext t; simp [wrap,app_assoc]
  | child hg hw =>
    rw [List.append_assoc]
    simpa only [marked,List.cons_append,app_assoc] using hg.child (hw.append hf)

theorem Slot.moving (h : Slot P b A d F) (hc : cof x = .omega) :
    Scheme.Moving (Rep P b) A d x (F x) := by
  refine ⟨h.pos,(h.omega hc 0).1,?_⟩
  intro n N ht
  rw [(h.omega hc _).2]
  exact h.ground ht

theorem Row.nonempty (h : Row d L x) (ha : Atomic P) (hl : Lift.W ≤ b)
    (hg : Slot P b A d F) (hn : L ≠ []) (hd : D.1 = A ++ L)
    (hr : Roots D.1 (F x)) (ih : Induct (Rep P b) D) :
    Solved P (Rep P b) D (F x) := by
  induction h generalizing A F with
  | nil => contradiction
  | plain h ht _ =>
    rw [← List.append_assoc] at hd
    exact (hg.follow h).plain_solved ha hl ht hd hr ih
  | @mark d L R M x y v hf hh ht _ rec =>
    rw [← List.append_assoc] at hd
    have hp := hg.follow hf
    have hw := hp.child hh
    by_cases hm : M = []
    · subst M
      have he : v = z := by rw [← ht.eval];rfl
      rw [lift_nil,List.append_nil] at hd
      rw [he,app_z_right] at hr ⊢
      by_cases hq : R = []
      · subst R
        have he : y = z := by
          generalize hh' : ([] : Mat) = B at hh
          cases hh with
          | nil => rfl
          | plain => simp [block] at hh'
          | mark => simp [marked] at hh'
        rw [he,app_z_right] at hr ⊢
        exact hp.mark_end hd hr ih
      have h' : Slot P b (A ++ L ++ marked 0 d []) (d+1)
          (fun t => F (app x (node 0 (app Lift.W t)))) := hp.child .nil
      exact rec h' hq (by simpa [marked] using hd) hr
    by_cases hz : col M (M.length-1) = (0,0,0)
    · exact hp.mark_tip hh ht hm hz hd hr ih
    rw [← app_assoc Lift.W] at hr ⊢
    exact moving_solved (hw.moving (Tower.limit_cof ht hm hz).2) ht hm hz
      (by simpa [marked] using hd) hr ih

theorem Row.succ (s : After.Base P b) (hf : Row 1 L x)
    (ht : Tree M y) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (hd : D.1 = P ++ L ++ liftBy 1 M) (hr : Roots D.1 (wrap (app b x) y))
    (ih : Induct (Rep P b) D) : Solved P (Rep P b) D (wrap (app b x) y) := by
  have ha := s.seed.atomic
  have hn : D.1 ≠ [] := by rw [hd];simp [ha.1]
  have hd' : D.1 = graft (P++L) M := hd
  have hi : SInvX (graft (P++L) M) := hd' ▸ (sInvX_std' D.2.1).resolve_left D.2.2
  have he := Graft.zero_step (hf.layout.atomic ha) hi hm hz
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
    by rw [hc]; exact (Slot.root hf).ground (ht.child hm 1).1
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
    (h : Rep P b D.1 t) (ho : isOT t = true) : Solved P (Rep P b) D t := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing t with
  | h D rec =>
    have ih : Induct (Rep P b) D := fun E he _ hg hx => (rec E (BMRank.rank_lt_iff.mp he) hg hx).1
    have hr := (h.data s D.2 ho).2.2
    obtain ⟨_,_,⟨L,x,M,y,hf,ht,rfl,rfl⟩,hd,rfl⟩ := h
    rw [← List.append_assoc] at hd
    by_cases hm : M = []
    · subst M
      have he : y = z := by rw [← ht.eval];rfl
      rw [lift_nil,List.append_nil] at hd
      rw [he,app_z_right] at hr ⊢
      by_cases hq : L = []
      · subst L
        have hx : x = z := by
          generalize hh' : ([] : Mat) = B at hf
          cases hf with
          | nil => rfl
          | plain => simp [block] at hh'
          | mark => simp [marked] at hh'
        rw [List.append_nil] at hd
        rw [hx,wrap,app_z_right]
        refine ⟨hd.symm ▸ s.seed.tree,?_⟩
        intro E _ hp he
        have hx := Peel.lex.mp he
        rw [hd] at hx
        exact (seqlex_irrefl _ (TRIO.seqlex_trans hp hx)).elim
      have h' : Slot P b P 1 (wrap b) := by
        simpa using Slot.root (P := P) (b := b) .nil
      exact hf.nonempty s.seed.atomic hl h' hq hd hr ih
    rw [wrap,← app_assoc] at hr ⊢
    by_cases hz : col M (M.length-1) = (0,0,0)
    · exact hf.succ s ht hm hz hd hr ih
    exact moving_solved ((Slot.root hf).moving (Tower.limit_cof ht hm hz).2) ht hm hz hd hr ih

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
end Ytosk.Inverse.Badge
