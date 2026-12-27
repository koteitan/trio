import Inverse.FanFocus

namespace Ytosk.Inverse.Fan
open T Levels Forest
open Stack (Tree Roots)
open Principal (standard)
open Groups (liftBy lift_shift)
open Badge (Layout Floor)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open March (carry peak)
open Ramp (ridge prior Edge Close Aligned Soft mass_high)
open Deep (Small Reading ground idx_lt idx_ne Fleet plain_cons tag_cons shift shift_back shift_zero shift_row shift_next shift_ground)
variable {a x y v b w u t μ η g : T} {r k d e i n s m : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}
open Nested (upper_mono app_lt)
open Deep (nat_lt)


open Scheme (Induct Solved solved_of_cover cap_solved)
open BMRank (rank)
open Relation Graft
open Mountain (Increasing Between)
variable {D E : trio.State}

open Nested (cap_tree increasing)

variable {H : Mat → T → Prop}
open Normal (omega_above)
structure Moving (H : Mat → T → Prop) (A : Mat) (e : Nat) (x y : T) : Prop where
  pos : 0 < e
  limit : Ytosk.cof y = .omega
  move : ∀ n {N : Mat}, Tree N (fs x (natT (n+2))) →
    H (A ++ liftBy e N) (fs y (natT (n+2)))

theorem moving_solved (h : Moving H A d x y) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) ≠ (0,0,0)) (hd : D.1 = A ++ liftBy d M)
    (hr : Roots D.1 y) (ih : Induct H D) : Solved P H D y := by
  obtain ⟨hx,hc⟩ := Tower.limit_cof ht hm hz
  have ho := ht.data.2.2.ot
  have hn : D.1 ≠ [] := by
    rw [hd]; exact List.length_pos_iff.mp (by rw [List.length_append,Groups.lift_length]; have := List.length_pos_iff.mpr hm; omega)
  have hs : standard (A ++ liftBy d M) := hd ▸ D.2
  have hh (j : Nat) : ∃ (B E : trio.State), E.1 = A ++ liftBy d B.1 ∧
      rank E < rank D ∧ Tree B.1 (fs x (natT (j+2))) ∧ H E.1 (fs y (natT (j+2))) ∧
      Tree E.1 (fs y (natT (j+2))) := by
    have hf := omega_ot ho hc (j+2)
    let B := ht.cut.descend _ hf.1 ht.cut.last .refl (hf.2.le.trans_eq ht.eval.symm)
    have hb := ht.path ht.cut.last rfl B.2.1
    rw [val_unique (evaluate_val B.1.2.1 B.1.2.2) B.2.2] at hb
    have hb0 : rank B.1 < rank ht.cut.last := (Woods.tree_lt hb (show Tree ht.cut.last.1 x from ht)).mpr hf.2
    let E : trio.State := ⟨_,Woods.down d h.pos A hs hb0.le⟩
    have he : rank E < rank D := by
      rw [Peel.lex,hd]; exact (Woods.compare _ _).mpr (Peel.lex.mp hb0)
    have hg : H E.1 (fs y (natT (j+2))) := h.move j hb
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
      exact Peel.lex.mp ((Woods.tree_lt (D := trio.step ht.cut.last i) hi hb).mpr (hj.trans (increasing hc (Nat.lt_succ_self (j+1)))))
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
  exact ⟨E,he,_,hg,hj.trans (increasing h.limit (Nat.lt_succ_self (j+1)))⟩

theorem solved_seq (hn : D.1 ≠ []) (hr : Roots D.1 y) (hc : cof y = .omega)
    (h : ∀ n, ∃ t, H (expand D.1 (n+3)) t ∧ isOT t = true ∧
      fs y (natT n) ≤ t ∧ t < y) (ih : Induct H D) : Solved P H D y := by
  have hh (n : Nat) : ∃ t, Tree (trio.step D (n+3)).1 t ∧ fs y (natT n) ≤ t ∧ t < y := by
    obtain ⟨t,ht,ho,hl⟩ := h n
    exact ⟨t,ih (trio.step D (n+3)) (BMRank.decrease ⟨hn,_,rfl⟩) ht ho,hl⟩
  apply solved_of_cover _ hn
  · intro n
    obtain ⟨v,hv,ho,_⟩ := h n
    exact ⟨trio.step D (n+3),BMRank.le (expansion_reach D (by omega)),
      BMRank.decrease ⟨hn,_,rfl⟩,v,hv,ho⟩
  have hd (n : Nat) : Certified (trio.step D n).1 ∧ evaluate (trio.step D n).1 < y := by
    obtain ⟨t,ht,_,hl⟩ := hh n
    have hx := expansion_reach D (by omega : n ≤ n+3)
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
  exact ⟨n+3,hn.le.trans (hh.trans_eq hv.eval.symm)⟩

theorem Active.solve (hp : Run g z 1 L x b) (h : Active g r 1 M y)
    (hf : Edge z x b r y) (hd : D.1 = P++L++M)
    (hr : Roots D.1 (psi z (feed z b r y) z)) (ih : Induct (Rep P g) D) :
    Solved P (Rep P g) D (psi z (feed z b r y) z) := by
  obtain ⟨hg,k,i,e,A,t,v,u,hs,hl,hg',ht,hu⟩ := h
  obtain ⟨hy,hns,_⟩ := Normal.diag_arg hg'
  obtain ⟨u',hl',hw⟩ := hf.next_diag hg' hl hy hns
  have hseed := hs.seed hl' (hw.ot_node hr.ot)
  have hn : D.1 ≠ [] := by obtain ⟨_,_,he,_⟩ := hg;rw [hd,he];simp
  have hv : feed z b r y ≠ z ∧ isSucc (feed z b r y) = false := by
    rcases step_cases (a := z) (b := b) hf.child with ⟨B,hB⟩|⟨he,_⟩
    · rw [feed,hB,isSucc_app _ (by simp)]
      exact ⟨fun h => (show psi (idx r) y z ≠ z by simp) (app_eq_z h).2,hg'.not_succ⟩
    rw [feed,he];exact ⟨hy,hns⟩
  apply solved_seq hn hr hw.cof_omega _ ih
  intro n
  obtain ⟨j,hj,R,hq,he⟩ := hu n
  obtain ⟨l,hjl,hf',hh⟩ := hf.diagonal (fun hu ho => hs.seed hu ho) hg' hl ht j (by omega)
  have hlo := hw.fs_le_fsD (Interval.gam_lower hg'.node.2 (node k v) (Nat.le_of_succ_le (hj.trans hjl)))
  obtain ⟨ho,hhi⟩ := fsD_seed hseed hw hr.ot l
  have he' : fsD (psi z (feed z b r y) z) (gamS (idx k) t (node k v) l) =
      psi z (feed z b r (fsD y (Normal.index k t v j))) z := by
    rw [fsD_psi hv.1 hv.2];exact congrArg (fun t => psi z t z) hh
  rw [he'] at hlo ho hhi
  rw [hd,he,List.append_assoc]
  obtain ⟨Q,w,rfl,hu,_⟩ := hq
  exact ⟨_,⟨_,_,(hp.attach hu hf').body,rfl,rfl⟩,ho,hlo,hhi.1⟩

theorem Branch.solve (h : Branch g k z 1 A e y) (ha : Atomic P)
    (hd : D.1 = P++A++[(e,k+1,0)]) (hr : Roots D.1 (psi z y z)) (ih : Induct (Rep P g) D) :
    Solved P (Rep P g) D (psi z y z) := by
  obtain ⟨rfl,hh⟩ := h.root_level ha (hd ▸ D.2)
  obtain ⟨_,v,hv,ho,hl,hb⟩ := h.drop rfl
  have hc : cof y = .big z := h.data.2.1
  have hseed := hl.soft.seed hr.ot hc le_rfl ho hb
  have hx : Rep P g (P++A) (psi z v z) := ⟨_,_,hv.body,rfl,rfl⟩
  obtain ⟨ht,ht'⟩ := cap_tree hd hh hc hr hseed hx (by
    intro i ht
    rw [gamS,List.append_assoc]
    exact ⟨_,_,h.fill_zero ht (by cases i <;>simp [gamS])
      (isOT_diag_seed hr.ot hc (lt_irrefl' _) hseed i),rfl,rfl⟩) ih
  exact cap_solved (by rw [hd];simp) ht ht'

theorem solve_seq (hd : D.1 = P++M) (hn : D.1 ≠ []) (hr : Roots D.1 (psi z y z))
    (hc : cof y = .omega) (hi : Increasing y)
    (hs : ∀ n, ∃ j R, n < j ∧ Body g z 1 R (fs y (natT j)) ∧
      expand (P++M) (n+3) = P++R)
    (ih : Induct (Rep P g) D) : Solved P (Rep P g) D (psi z y z) := by
  have hx := (omega_psi z hc 0).1
  apply solved_seq hn hr hx _ ih
  intro n
  obtain ⟨j,R,hj,hq,he⟩ := hs n
  have ho := omega_ot hr.ot hx j
  rw [(omega_psi _ hc _).2] at ho
  rw [hd,he,(omega_psi _ hc _).2]
  exact ⟨_,⟨_,_,hq,rfl,rfl⟩,ho.1,(psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hi hj⟩)).le,ho.2⟩

theorem Wall.solve (h : Wall g z 1 M y) (hd : D.1 = P++M)
    (hn : D.1 ≠ []) (hr : Roots D.1 (psi z y z)) (ih : Induct (Rep P g) D) :
    Solved P (Rep P g) D (psi z y z) := by
  have hc := (omega_psi z h.limit 0).1
  have pick (n : Nat) : ∃ (E : trio.State) (j : Nat), n+1 < j ∧ rank (trio.step D n) ≤ rank E ∧
      rank E < rank D ∧ Rep P g E.1 (psi z (fs y (natT j)) z) ∧ Tree E.1 (psi z (fs y (natT j)) z) := by
    obtain ⟨j,R,hj,hq,_,he⟩ := h.move n
    obtain ⟨E,he',hl,hh⟩ := Between.state (R := P++R) (n := n) hn (by rw [hd];exact he P)
    have hr' : Rep P g E.1 (psi z (fs y (natT j)) z) := ⟨_,_,hq,he',rfl⟩
    have ho := (omega_ot hr.ot hc j).1
    rw [(omega_psi z h.limit _).2] at ho
    exact ⟨E,j,hj,hl,hh,hr',ih E hh hr' ho⟩
  apply Scheme.solved_of_cover _ hn
  · intro n
    obtain ⟨E,j,hj,hl,hh,hg,ht⟩ := pick n
    exact ⟨E,hl,hh,_,hg,ht.data.2.2.ot⟩
  apply Woods.cofinal_tree hn hr
  · intro n
    obtain ⟨E,j,_,hl,_,_,ht⟩ := pick n
    obtain ⟨B,k,hk,_,hh,_,hu⟩ := pick j
    have hv := (omega_ot hr.ot hc k).2
    rw [(omega_psi _ h.limit _).2] at hv
    exact ⟨B,hl.trans_lt ((Woods.tree_lt ht hu).mpr (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h.inc (by omega : j < k)⟩))),hh,_,hu,hv⟩
  intro t ht hl
  obtain ⟨n,hg⟩ := Normal.omega_above hr.ot hc ht hl
  obtain ⟨E,j,hj,_,hh,_,hu⟩ := pick (n+1)
  rw [(omega_psi _ h.limit _).2] at hg
  exact ⟨E,hh,_,hu,hg.trans (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h.inc (by omega : n+1 < j)⟩))⟩

theorem Repeating.solve (h : Repeating g z 1 M y) (hd : D.1 = P++M)
    (hn : D.1 ≠ []) (hr : Roots D.1 (psi z y z)) (ih : Induct (Rep P g) D) :
    Solved P (Rep P g) D (psi z y z) := by
  apply solve_seq hd hn hr h.1.cof (fun _ _ hh => h.1.fs_mono_nat' hh) _ ih
  intro n
  obtain ⟨j,R,hj,hq,_,he⟩ := h.2 n
  exact ⟨j,R,by omega,hq,he P⟩

theorem Changing.solve (h : Changing g z 1 A e x y) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) ≠ (0,0,0)) (hd : D.1 = P++(A++liftBy e M))
    (hr : Roots D.1 (psi z y z)) (ih : Induct (Rep P g) D) : Solved P (Rep P g) D (psi z y z) := by
  rw [← List.append_assoc] at hd
  apply moving_solved _ ht hm hz hd hr ih
  refine ⟨h.pos,(omega_psi _ h.limit 0).1,?_⟩
  intro n N hg
  rw [List.append_assoc,(omega_psi _ h.limit _).2]
  exact ⟨_,_,h.move n hg,rfl,rfl⟩

theorem positive (ha : Atomic P) (hp : Run g z 1 L x b) (hg : Body g (idx r) 2 M y)
    (hf : Edge z x b r y) (hd : D.1 = P ++ (L ++ block r 1 M))
    (hr : Roots D.1 (psi z (feed z b r y) z)) (ih : Induct (Rep P g) D) :
    Solved P (Rep P g) D (psi z (feed z b r y) z) := by
  have hn : D.1 ≠ [] := by rw [hd];simp [block]
  have hs : standard (P ++ L ++ block r 1 M) := by rw [List.append_assoc,← hd];exact D.2
  cases hg.focus hs with
  | empty =>
    rw [hf.leaf] at hr ⊢
    exact (Branch.leaf hp hf).solve ha (by simpa [block] using hd) hr ih
  | branch hb hk =>
    exact (Branch.up hp hb (Strip.mono hk) hf).solve ha (by simpa [block] using hd) hr ih
  | active hv => exact hv.solve hp hf (by rw [List.append_assoc];exact hd) hr ih
  | ridgeCase => exact (face_wall hp hf).solve hd hn hr ih
  | tag ht hne => exact (ht.wall hne hp hf).solve hd hn hr ih
  | wall hw => exact (hw.up hp hf).solve hd hn hr ih
  | changing hc ht hm hz =>
    exact (hc.up hp hf).solve ht hm hz (by simpa [block] using hd) hr ih
  | tip ht => exact (ht.up hp hf).solve hd hn hr ih
  | repeating hh => exact (hh.up hp hf).solve hd hn hr ih

theorem Run.succ (s : After.Base P g) (hf : Run g z 1 L w b)
    (ht : Tree M y) (hot : isOT (app w y) = true) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (hd : D.1 = P ++ L ++ liftBy 1 M) (hr : Roots D.1 (wrap b y))
    (ih : Induct (Rep P g) D) : Solved P (Rep P g) D (wrap b y) := by
  have ha := s.seed.atomic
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



end Ytosk.Inverse.Fan

namespace Ytosk.Inverse.Fan
open T Levels Forest
open Deep (Small Reading ground idx_lt idx_ne Fleet shift shift_back shift_zero shift_row shift_next shift_ground)
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift)
open Badge (Layout Floor)
variable {a x y v b w u t μ η g : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}
open Scheme (Induct Solved solved_of_cover cap_solved)
open BMRank (rank)
open Relation
open Graft hiding endArg
open Mountain (Increasing Between)
open Pier (endArg)
variable {D E : trio.State}

open Nested (cap_tree increasing)
theorem resolve (s : After.Base P g) (h : Rep P g D.1 t) (ho : isOT t = true) :
    Solved P (Rep P g) D t := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing t with
  | h D rec =>
    have ih : Induct (Rep P g) D := fun E he _ hg hx => (rec E (BMRank.rank_lt_iff.mp he) hg hx).1
    have hr := (h.data s D.2 ho).2.2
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
        refine ⟨hd.symm ▸ s.seed.tree,?_⟩
        intro E _ hp he
        have hx := Peel.lex.mp he
        rw [hd] at hx
        exact (seqlex_irrefl _ (TRIO.seqlex_trans hp hx)).elim
      | snoc hp hg hv hn hh =>
        exact positive s.seed.atomic hp (.mk hg hv hn) hh hd hr ih
    by_cases hz : col M (M.length-1) = (0,0,0)
    · rw [← List.append_assoc] at hd
      exact hf.succ s ht hot hm hz hd hr ih
    exact (hf.change (by decide) ht (Tower.limit_cof ht hm hz).2 hot).solve ht hm hz hd hr ih

theorem exhaust (s : After.Base P b)
    (h : Rep P b D.1 t) (ho : isOT t = true)
    (ha : Atomic E.1) (hp : TRIO.seqlex P E.1) (he : rank E ≤ rank D) :
    Rep P b E.1 (evaluate E.1) ∧ isOT (evaluate E.1) = true := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing t with
  | h D rec =>
    obtain ⟨ht,hc⟩ := resolve s h ho
    rcases he.eq_or_lt with h'|h'
    · rw [Common.injective h',ht.eval];exact ⟨h,ho⟩
    obtain ⟨B,hb,hh,v,hv,hv'⟩ := hc E ha hp h'
    exact rec B (BMRank.rank_lt_iff.mp hh) hv hv' hb

theorem range (s : After.Base P b)
    (h : Rep P b D.1 t) (ho : isOT t = true) : Low.Range P D.1 := by
  intro E hc hp he
  obtain ⟨hr,hv⟩ := exhaust s h ho hc.1 hp (Criterion.lex_le he)
  exact ⟨(resolve s hr hv).1,(hr.data s E.2 hv).2.1⟩

#print axioms resolve
#print axioms range
end Ytosk.Inverse.Fan

