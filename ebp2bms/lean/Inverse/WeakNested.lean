import Inverse.WeakTriple

/-! # Nested finite indices at and above the (110)(221)(320) threshold -/
namespace Ytosk.Inverse.Weak.Nest
open T Forest Nested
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
open Alternating (apex)


theorem bounded (s : Base P g) (h : Run g z 1 L x b) (hs : standard (P ++ L))
    (hl : apex ≤ g) :
    ∃ y, x = app g y ∧ head y ≤ Low.part apex := by
  induction L using WellFounded.induction (measure (fun L : Mat => L.length)).wf generalizing x b with
  | h K ih =>
   cases h with
   | root => exact ⟨z,(app_z_right _).symm,z_le _⟩
   | first he => exact (Alternating.endArg_lt.not_ge (he ▸ hl)).elim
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
     have hu : app u v < apex := Nested.app_lt (h'.bound (by decide))
       ((Normal.tree_small ht).trans (by decide))
     refine ⟨app q (node 0 (app u v)),by rw [hq,app_assoc],?_⟩
     cases q with
     | z => exact (Low.part_lt hu).le
     | psi => exact hb'
theorem data (s : Base P g) (hl : apex ≤ g) (hp : Low.Large P apex)
    (h : Rep P g N t) (hs : standard N) (ho : isOT t = true) : Roots N t := by
  obtain ⟨M,y,hg,rfl,rfl⟩ := h
  by_cases hm : M = []
  · subst M;rw [List.append_nil,hg.empty];exact s.tree.data.2.2
  obtain ⟨L,x,b,N,v,rfl,rfl,hf,ht,hv⟩ := hg.unpack
  have hs' := hs
  rw [← List.append_assoc] at hs'
  have hs' := Sibling.take (i := (P++L).length) hs'
  rw [List.take_left] at hs'
  obtain ⟨q,hq,hb⟩ := bounded s hf hs' hl
  have hr := hf.read.1 (Nested.ground ht _) hv
  have hn : head (app q v) ≤ Low.part apex := by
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
  have hr' : Nested.Reading 1 (L ++ liftBy 1 N) (app q v) := by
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



theorem resolve (s : Base P g) (hl : apex ≤ g) (hp : Low.Large P apex) (h : Rep P g D.1 t) (ho : isOT t = true) :
    Solved P (Rep P g) D t := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing t with
  | h D rec =>
    have ih : Induct (Rep P g) D := fun E he _ hg hx => (rec E (BMRank.rank_lt_iff.mp he) hg hx).1
    have hr := data s hl hp h D.2 ho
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
      | first he _ _ _ _ _ =>
        exact (Alternating.endArg_lt.not_ge (he ▸ hl)).elim
      | snoc hp hg hv hn hh =>
        exact positive s.atomic hp (.mk hg hv hn) hh hd hr ih
    by_cases hz : col M (M.length-1) = (0,0,0)
    · rw [← List.append_assoc] at hd
      exact successor s hf ht hot hm hz hd hr ih
    exact (hf.change (by decide) ht (Tower.limit_cof ht hm hz).2 hot).solve ht hm hz hd hr ih



open Alternating (ceiling limit stripe tower expand_limit stripe_succ stripe_run result under tower_ot
  boundary value kids layout form fs_ceiling cof_ceiling)

theorem raw (s : Base P b) (hp : Low.Large P apex) (hs : standard (limit P)) :
    Snoc.arg (limit P) = app (Snoc.arg P) (Low.part apex) := by
  have he := prefix_terms (boundary s.atomic hs) (by rw [form,List.take_left])
    hs.1 hs.2 s.tree.data.1 s.tree.data.2.1
  unfold Snoc.arg
  rw [(kids s.atomic hs).1,List.map_append,he,List.map_singleton,
    value s.atomic hs (consistent hs.1 hs.2)]
  exact Weak.fold ((raw_form _).append (.of_ot (by decide : isOT (Low.part apex) = true)) hp)

theorem ceiling_ot (s : Base P b) (hp : Low.Large P apex) : isOT (ceiling b) = true := by
  unfold ceiling result
  split
  · decide
  rename_i hn
  have hh := le_of_not_gt hn
  have hb := s.tree.data.2.2.ot
  have ht : isOT (app b (node 0 apex)) = true :=
    isOT_app_of (isOT_arg hb) (by decide) (s.ge hp)
  refine isOT_psi_iff.mpr ⟨rfl,ht,rfl,z_le _,?_⟩
  intro q hq
  rw [comps_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (comps_lt hb _ hq).trans_le (le_app_self _ _)
  have hx : ∀ g ∈ comps z (node 0 apex), g ≤ apex := by decide
  exact ((hx _ hq).trans hh).trans_lt (lt_app_of (by decide : node 0 apex ≠ z))

theorem stripe_rep (h : Base P b) (hp : Low.Large P apex) (hb : apex ≤ b) (n : Nat) :
    Rep P b (expand (limit P) (n+1)) (wrap b (tower (n+1))) := by
  have hh : isOT (node 0 (upper (tower n))) = true := tower_ot (n+1)
  have hu : Run b (idx 0) 2 ((2,2,1)::stripe 3 n) (upper (tower n)) (upper (tower n)) :=
    Bundle.nil.attach (stripe_run b n 3).body (isOT_arg hh) 0
  have hl := (under n).trans_le hb
  have hw := isOT_app_of (isOT_arg h.tree.data.2.2.ot) hh (fun q hq =>
    (Low.part_lt (under n)).le.trans (h.ge hp q hq))
  have ho := (omega_ot (ceiling_ot h hp) (cof_ceiling b) n).1
  rw [fs_ceiling,if_neg hb.not_gt] at ho
  have he : feed z b 0 (upper (tower n)) = app b (tower (n+1)) :=
    step_append hh hw fun he => (hl.not_ge (le_of_lt he)).elim
  have hf : Edge z b b 0 (upper (tower n)) :=
    ⟨⟨fun h _ => (((z_le _).trans_lt hl).ne' h).elim,
      .inl ⟨hh,by rw [he];exact ho,hw,hw,fun _ ht => (hl.not_ge (le_of_lt ht)).elim,
      fun _ _ _ he => (show z ≠ idx 0 by decide) he |>.elim⟩⟩,fun _ => rfl⟩
  have hg := (Run.root h.tree.data.2.2.ot).attach hu hf
  rw [he] at hg
  exact ⟨_,_,hg.body,by rw [expand_limit,stripe_succ];rfl,rfl⟩

theorem child (h : Base P b) (hp : Low.Large P apex) (hb : apex ≤ b) (hs : standard (limit P)) (n : Nat) :
    Tree (expand (limit P) (n+1)) (fs (ceiling b) (natT n)) := by
  have ho := (omega_ot (ceiling_ot h hp) (cof_ceiling b) n).1
  rw [fs_ceiling,if_neg hb.not_gt] at ho ⊢
  exact (resolve (D := trio.step ⟨_,hs⟩ (n+1)) h hb hp (stripe_rep h hp hb n) ho).1

theorem tree (h : Base P b) (hp : Low.Large P apex) (hb : apex ≤ b) (hs : standard (limit P)) :
    Tree (limit P) (ceiling b) := by
  let f : Nat → T := fun n => match n with
    | 0 => psi z b z
    | j+1 => fs (ceiling b) (natT j)
  have ha : Atomic (limit P) := by rw [form];exact layout.atomic h.atomic
  have hr : Roots (limit P) (ceiling b) := by
    have ho := ceiling_ot h hp
    rw [ceiling,result,if_neg hb.not_gt] at ho ⊢
    exact h.extend ha hs.1 hs.2 (raw h hp hs) ho
  refine .node f hs.1 hs.2 hr ?_ ?_ ?_
  · rintro (_|n) _
    · rw [expand_limit,show stripe 1 0 = [] from rfl,List.append_nil];exact h.tree
    exact child h hp hb hs n
  · rintro (_|n) _
    · rw [ceiling,result,if_neg hb.not_gt]
      exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt_app_of (by simp [node])⟩)
    exact (omega_ot (ceiling_ot h hp) (cof_ceiling b) n).2
  intro y hy hl
  obtain ⟨n,he⟩ := fs_cof_omega _ (ceiling_ot h hp) (cof_ceiling b) _ hy hl
  exact ⟨n+1,he.le⟩


#print axioms data
#print axioms resolve
#print axioms tree
end Ytosk.Inverse.Weak.Nest
