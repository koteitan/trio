import Inverse.WeakStripe

/-! # Repeated pairs at a root with argument at least psi_w(W_w + 1) -/
namespace Ytosk.Inverse.Weak.Train
open T Forest Fan
open Levels (node idx lift_nil)
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open Normal (feed empty_tree omega_ot)
open Mountain (upper)
variable {a x y v b w u t g : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}
open Scheme (Induct Solved)
open BMRank (rank)
open Relation Graft
variable {D E : trio.State}
open Upper (threshold)
open Nested (app_lt upper_mono)
open March (peak carry)
open Ramp (ridge)
variable {m : Nat}

theorem feed_lt (h : Ramp.Edge a x b r y) (hb : b < threshold) (hy : y < threshold) :
    feed a b r y < threshold := by
  have hx : node r y < threshold := (Normal.small_node _ _).trans (by decide)
  have hf (t : T) (hh : Normal.Frame a x t r y) (ht : t < threshold) :
      feed a t r y < threshold := by
    by_cases hz : t = z
    · subst t
      rw [feed,step_first hh.child]
      split
      · refine app_lt ?_ ?_
        · exact (le_app_self _ _).trans_lt ((hiP_loP (idx r) y).trans_lt hy)
        split
        · exact z_lt_psi _ _ _
        exact hx
      exact hx
    rw [hh.append (.inl hz)]
    exact app_lt ht hx
  rcases h.view with hh|⟨_,hl,hv,hh,_⟩
  · exact hf _ hh hb
  rw [Mountain.reset hl hv];exact hf _ hh (by decide)

theorem carry_lt {x : T} (hx : x < threshold) (m : Nat) : carry m x < threshold := by
  induction m with
  | zero => exact hx
  | succ n ih =>
    rw [March.carry_next]
    exact app_lt (by decide : ridge < threshold) ih

theorem peak_lt (m r : Nat) : peak m r < threshold :=
  carry_lt ((March.prior_lt r).trans (by decide)) _

theorem packet_lt {S : Mountain.Cargo} (h : Packet m r S) : cost m S < threshold := by
  apply carry_lt
  have hh := h.small
  clear h
  induction S with
  | nil => exact z_lt_psi _ _ _
  | cons p S ih =>
    rw [Mountain.weight]
    have hp := (hh p List.mem_cons_self).trans (Normal.small_node _ _)
    exact app_lt (upper_mono (hp.trans (lt_app_of (by decide : one ≠ z))))
      (ih fun q hq => hh _ (List.mem_cons_of_mem _ hq))

theorem bound (h : Run g a d L x b) (ha : a ≠ z) : b < threshold := by
  induction h using Run.rec (motive_2 := fun _ _ _ _ _ => True) with
  | nil | sky => exact z_lt_psi _ _ _
  | root => contradiction
  | mark hh _ _ => exact packet_lt hh
  | ridgeCase =>
    rw [snow,cost,March.carry_next]
    exact psi_lt_psi_z_iff.mpr (psi_lt_psi_z_iff.mp (by decide : ridge < threshold))
  | peak => exact peak_lt _ _
  | mk => trivial
  | snoc _ _ ht _ hf ih ih' =>
    exact feed_lt hf (ih ha) (app_lt (ih' (by simp [idx,natT])) ((Normal.tree_small ht).trans (by decide)))


theorem bounded (s : Base P g) (h : Run g z 1 L x b) (hs : standard (P ++ L)) :
    ∃ y, x = app g y ∧ head y ≤ Low.part threshold := by
  induction L using WellFounded.induction (measure (fun L : Mat => L.length)).wf generalizing x b with
  | h K ih =>
   cases h with
   | root => exact ⟨z,(app_z_right _).symm,z_le _⟩
   | @snoc _ x b w u v r _ L R M h h' ht _ _ =>
     rw [← List.append_assoc] at hs
     have hi := (sInvX_std' hs.1).resolve_left hs.2
     have hb := Levels.Seat.start hi (h.atomic s.atomic) List.take_left
     have hc : col (P ++ L ++ (1,r+1,0)::(R ++ liftBy 2 M)) (P++L).length = (1,r+1,0) :=
       Blocks.col_right _ ((1,r+1,0)::(R ++ liftBy 2 M)) 0
     have hh := hi.r1s _ _ (hb.parent (e0_of_col hc))
     rw [e1_of_col hc,hi.r01 _ hi.e00] at hh
     obtain rfl : r = 0 := by omega
     have hs' := Sibling.take (i := (P++L).length) hs
     rw [List.take_left] at hs'
     obtain ⟨q,hq,hb'⟩ := ih L (by change L.length < (L ++ (1,1,0)::(R ++ liftBy 2 M)).length;simp) h hs'
     have hu : app u v < threshold := Nested.app_lt (bound h' (by decide))
       ((Normal.tree_small ht).trans (by decide))
     refine ⟨app q (node 0 (app u v)),by rw [hq,app_assoc],?_⟩
     cases q with
     | z => exact (Low.part_lt hu).le
     | psi => exact hb'

theorem data (s : Base P g) (hp : Low.Large P threshold)
    (h : Rep P g N t) (hs : standard N) (ho : isOT t = true) : Roots N t := by
  obtain ⟨M,y,hg,rfl,rfl⟩ := h
  by_cases hm : M = []
  · subst M;rw [List.append_nil,hg.empty];exact s.tree.data.2.2
  obtain ⟨L,x,b,N,v,rfl,rfl,hf,ht,hv⟩ := hg.unpack
  have hs' := hs
  rw [← List.append_assoc] at hs'
  have hs' := Sibling.take (i := (P++L).length) hs'
  rw [List.take_left] at hs'
  obtain ⟨q,hq,hb⟩ := bounded s hf hs'
  have hr := hf.read.1 (Deep.ground ht _) hv
  have hn : head (app q v) ≤ Low.part threshold := by
    cases q with
    | z => exact (head_le_self v).trans ((val_lt_Om1 (Tower.val ht)).le.trans (Low.part_le _))
    | psi => exact hb
  rw [hq,app_assoc] at hr
  have he : spArg z g (app q v) = app b v := by
    have hh := Ytosk.sp_fold v b ho
    rw [sp_eq_spArg] at hh
    have hu := hf.read.2
    rw [hq,spArg_app] at hu
    have hg' : spArg z z g = g := by
      have hv' := Ytosk.sp_fold g z s.tree.data.2.2.ot
      rw [sp_eq_spArg] at hv'
      exact (psi.inj hv').2.1
    rw [hg'] at hu
    rw [spArg_app,hu,(psi.inj hh).2.1]
  have hr' : Deep.Reading 1 (L ++ liftBy 1 N) (app q v) := by
    generalize he : app g (app q v) = u at hr
    cases hr with
    | @root _ y h =>
      have hx : app q v = y := by
        rcases lt_trichotomy (app q v) y with hh|hh|hh
        · exact ((app_lt_app_left_iff g).mpr hh).ne he |>.elim
        · exact hh
        exact ((app_lt_app_left_iff g).mpr hh).ne he.symm |>.elim
      rw [hx];exact h
  have ha := hr'.shape.atomic s.atomic
  have hu := Marked.raw hr'.simple s (fun p h => hn.trans (hp _ h)) hm hs
  have hh := root_formula ha hs.1 hs.2
  rw [hu,spArg_app,s.normal,he] at hh
  rw [← hh]
  exact atom (consistent hs.1 hs.2) ha hs.1 hs.2 (by rw [hh];exact ho)


theorem successor (s : Base P g) (hf : Run g z 1 L w b)
    (ht : Tree M y) (hot : isOT (app w y) = true) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (hd : D.1 = P ++ L ++ liftBy 1 M) (hr : Roots D.1 (wrap b y))
    (ih : Induct (Rep P g) D) : Solved P (Rep P g) D (wrap b y) := by
  have ha := s.atomic
  have hn : D.1 ≠ [] := by rw [hd];simp [ha.1]
  have hd' : D.1 = graft (P++L) M := hd
  have hi : SInvX (graft (P++L) M) := hd' ▸ (sInvX_std' D.2.1).resolve_left D.2.2
  have he := Graft.zero_step (hf.atomic ha) hi hm hz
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
  let t := wrap b (evaluate (expand M 1))
  rw [hx,← app_assoc] at hot
  have hp : Rep P g (trio.step D 1).1 t :=
    ⟨_,_,.mk hf (ht.child hm 1).1 (isOT_app_left hot),
      by rw [← List.append_assoc];exact hc,rfl⟩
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



theorem resolve (s : Base P g) (hp : Low.Large P threshold) (h : Rep P g D.1 t) (ho : isOT t = true) :
    Solved P (Rep P g) D t := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing t with
  | h D rec =>
    have ih : Induct (Rep P g) D := fun E he _ hg hx => (rec E (BMRank.rank_lt_iff.mp he) hg hx).1
    have hr := data s hp h D.2 ho
    obtain ⟨_,_,hb,hd,rfl⟩ := h
    obtain ⟨L,x,b,M,y,rfl,rfl,hf,ht,hot⟩ := hb.unpack
    by_cases hm : M = []
    · subst M
      have he : y = z := by rw [← ht.eval];rfl
      rw [lift_nil,List.append_nil] at hd
      rw [he,app_z_right] at hr ⊢
      cases hf with
      | root =>
        rw [List.append_nil] at hd
        refine ⟨hd.symm ▸ s.tree,?_⟩
        intro E _ hp he
        have hx := Peel.lex.mp he
        rw [hd] at hx
        exact (seqlex_irrefl _ (TRIO.seqlex_trans hp hx)).elim
      | snoc hp hg hv hn hh =>
        exact positive s.atomic hp (.mk hg hv hn) hh hd hr ih
    by_cases hz : col M (M.length-1) = (0,0,0)
    · rw [← List.append_assoc] at hd
      exact successor s hf ht hot hm hz hd hr ih
    exact (hf.change (by decide) ht (Tower.limit_cof ht hm hz).2 hot).solve ht hm hz hd hr ih




#print axioms resolve
end Ytosk.Inverse.Weak.Train
