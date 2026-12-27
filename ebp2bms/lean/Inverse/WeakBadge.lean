import Inverse.WeakRidge

/-! # Marked nodes over an arbitrary normalized prefix -/
namespace Ytosk.Inverse.Weak.Marked
open T Forest Graft Relation Badge
open Levels (node idx lift_nil Window Seat FinitePath)
open Groups (liftBy lift_shift Protected)
open Stack (Tree Roots)
open Principal (standard)
open BMRank (rank)
open Normal (Body Piece block empty_tree many omega_ot)
open Scheme (Solved Induct solved_seq moving_solved)
open Woods (split_children)
open Low (part)
variable {F : T → T} {a x y v b w u t : T} {r k d e i n s : Nat}
  {A B C L R M N P : Mat} {D E : trio.State}

theorem small (h : Row d L x) (hy : head y ≤ part apex) :
    head (app x y) ≤ part apex := by
  induction h generalizing y with
  | nil => exact hy
  | plain _ g ih =>
    rw [app_assoc]
    exact ih (Low.part_lt (g.small.trans (lt_app_of (by decide : Om two ≠ z)))).le
  | @mark d L R M x w v _ g ht ih _ =>
    rw [app_assoc]
    apply ih
    apply le_of_lt
    apply Low.part_lt
    apply (app_lt_app_left_iff _).mpr
    have hb : head (app w v) < Om two := by
      have hv := (head_le_self _).trans_lt ((val_lt_Om1 (Tower.val ht)).trans
        (by decide : Om one < Om two))
      cases w with
      | z => exact hv
      | psi => exact g.low z
    generalize app w v = u at hb ⊢
    cases u with
    | z => exact z_lt_psi _ _ _
    | psi => exact psi_lt_psi_z_iff.mpr (psi_lt_psi_z_iff.mp hb)


theorem raw (h : Reading 1 M x) (s : Base P b)
    (he : ∀ q ∈ summands (Snoc.arg P), head x ≤ q)
    (hm : M ≠ []) (hs : standard (P ++ M)) :
    Snoc.arg (P ++ M) = app (Snoc.arg P) x := by
  have hw := h.shape
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hv : Window (P++M) 1 P.length M := ⟨by simp,by simp,fun h => by simp at h⟩
  have ha := Seat.start hi s.atomic List.take_left
  have hf : FinitePath (P++M) (valuation (P++M)) 0 := by
    intro q hq
    rw [Nat.eq_zero_of_le_zero hq.le, (consistent hs.1 hs.2 0 (ha.prev.trans_le ha.size)).2,
      vRhs,hi.r01 _ hi.e00,if_pos rfl]; rfl
  obtain ⟨hsuf,hp⟩ := h.read hv ha hi (consistent hs.1 hs.2) hf
  have hb := protect s.atomic hw hi hm (by simpa [Protected] using hp)
  have hh := prefix_terms hb List.take_left hs.1 hs.2 s.tree.data.1 s.tree.data.2.1
  unfold Snoc.arg
  rw [split_children,List.map_append,hsuf,hh]
  exact Weak.fold ((raw_form _).append (.of_ot h.ot) he)

theorem data (h : Rep P b N t) (s : Base P b) (hl : Low.Large P apex) (hs : standard N)
    (ho : isOT t = true) : Roots N t := by
  obtain ⟨M,x,hg,rfl,rfl⟩ := h
  have hr := hg.reading (isOT_app_right (isOT_arg ho))
  by_cases hm : M = []
  · obtain ⟨_,_,_,_,hf,ht,rfl,rfl⟩ := hg
    obtain ⟨hl,hm⟩ := List.append_eq_nil_iff.mp hm
    have hv := congrArg List.length hm
    rw [Groups.lift_length,List.length_nil] at hv
    have he := ht.eval.symm
    rw [List.length_eq_zero_iff.mp hv] at he
    rw [hl,hm,List.append_nil,List.append_nil,he,show evaluate [] = z from rfl,app_z_right]
    cases hf with
    | nil => simpa [wrap] using s.tree.data.2.2
    | plain => simp [block] at hl
    | mark => simp [marked] at hl
  have hh : head x ≤ part apex := by
    obtain ⟨_,_,_,_,hf,ht,rfl,rfl⟩ := hg
    exact small hf ((head_le_self _).trans ((val_lt_Om1 (Tower.val ht)).le.trans (Low.part_le _)))
  exact s.extend (hr.shape.atomic s.atomic) hs.1 hs.2
    (raw hr s (fun q hq => hh.trans (hl q hq)) hm hs) ho

theorem successor (s : Base P b) (hf : Row 1 L x)
    (ht : Tree M y) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (hd : D.1 = P ++ L ++ liftBy 1 M) (hr : Roots D.1 (wrap (app b x) y))
    (ih : Induct (Rep P b) D) : Solved P (Rep P b) D (wrap (app b x) y) := by
  have ha := s.atomic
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

theorem resolve (s : Base P b) (hp : Low.Large P apex) (hl : Lift.W ≤ b)
    (h : Rep P b D.1 t) (ho : isOT t = true) : Solved P (Rep P b) D t := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing t with
  | h D rec =>
    have ih : Induct (Rep P b) D := fun E he _ hg hx => (rec E (BMRank.rank_lt_iff.mp he) hg hx).1
    have hr := data h s hp D.2 ho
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
        refine ⟨hd.symm ▸ s.tree,?_⟩
        intro E _ hp he
        have hx := Peel.lex.mp he
        rw [hd] at hx
        exact (seqlex_irrefl _ (TRIO.seqlex_trans hp hx)).elim
      have h' : Slot P b P 1 (wrap b) := by
        simpa using Slot.root (P := P) (b := b) .nil
      exact hf.nonempty s.atomic hl h' hq hd hr ih
    rw [wrap,← app_assoc] at hr ⊢
    by_cases hz : col M (M.length-1) = (0,0,0)
    · exact successor s hf ht hm hz hd hr ih
    exact moving_solved ((Slot.root hf).moving (Tower.limit_cof ht hm hz).2) ht hm hz hd hr ih


theorem limit_raw (s : Base P b) (h : Low.Large P apex) (hs : standard (limit P)) :
    Snoc.arg (limit P) = app (Snoc.arg P) (part apex) := by
  have he : limit P = P ++ marked 0 1 [(2,2,0)] := by simp [limit,pair,marked]
  rw [he] at hs ⊢
  exact raw read_top s h (by decide) hs

theorem ceiling_ot (s : Base P b) (h : Low.Large P apex) (hb : apex ≤ b) :
    isOT (wrap b (part apex)) = true := by
  have ht := isOT_app_of (isOT_arg s.tree.data.2.2.ot) read_top.ot (s.ge h)
  have hl : apex < app b (node 0 apex) :=
    hb.trans_lt (lt_app_of (by decide : node 0 apex ≠ z))
  refine isOT_psi_iff.mpr ⟨rfl,ht,rfl,z_le _,?_⟩
  intro g hg
  rw [comps_app] at hg
  rcases List.mem_append.mp hg with h'|h'
  · exact (comps_lt s.tree.data.2.2.ot g h').trans_le (le_app_self _ _)
  apply lt_of_le_of_lt _ hl
  have hh : ∀ q ∈ comps z (node 0 apex), q ≤ apex := by decide
  exact hh _ h'

theorem limit_tree (s : Base P b) (h : Low.Large P apex) (hb : apex ≤ b)
    (hs : standard (limit P)) : Tree (limit P) (wrap b (part apex)) := by
  have hl : Lift.W < b := (lt_app_of (by decide : Om two ≠ z)).trans_le hb
  have ha : Atomic (limit P) := by
    rw [show limit P = P ++ marked 0 1 [(2,2,0)] by simp [limit,pair,marked]]
    exact read_top.shape.atomic s.atomic
  have he : ceiling b = wrap b (part apex) := if_neg hl.ne'
  have hr : Roots (limit P) (ceiling b) := by
    rw [he]
    exact s.extend ha hs.1 hs.2 (limit_raw s h hs) (ceiling_ot s h hb)
  rw [← he]
  suffices Solved P (Rep P b) ⟨_,hs⟩ (ceiling b) from this.1
  apply solved_seq ha.1 hr (limit_cof _)
  · intro n
    refine ⟨_,rep P _ _,?_⟩
    have ht := omega_ot hr.ot (limit_cof _) (n+1)
    rw [limit_fs,if_neg hl.ne'] at ht ⊢
    exact ⟨ht.1,(wrap_lt _ (series_strict (by omega))).le,ht.2⟩
  intro E _ _ he ho
  exact (resolve s h hl.le he ho).1

#print axioms resolve
#print axioms limit_tree
end Ytosk.Inverse.Weak.Marked

