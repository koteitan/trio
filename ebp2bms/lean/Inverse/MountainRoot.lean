import Inverse.MountainFocus
/-! # Normalization and cofinality at the countable root -/
namespace Ytosk.Inverse.Mountain
open T Levels Forest
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
variable {a x y v b w u t p q μ η : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}
variable {g : T}
open Badge (Layout Reading Floor Located marked)
open Scheme (Induct Solved solved_seq moving_solved cap_tree cap_solved)
open BMRank (rank)
open Relation Graft
variable {D E : trio.State}

theorem Active.solve (hp : Run g z 1 L x b) (h : Active g r 1 M y)
    (hf : Link z x b r y) (hd : D.1 = P++L++M)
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
  obtain ⟨l,hjl,hf',hh⟩ := hf.diagonal (fun hu ho => hs.seed hu ho) hg' hl ht j
  have hlo := hw.fs_le_fsD (Interval.gam_lower hg'.node.2 (node k v) (hj.trans hjl))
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
  obtain rfl := h.root_level ha (hd ▸ D.2)
  have hh : Located (P++A) e := by
    apply h.locate
    intro L x b h' N hi he
    exact ⟨_,Seat.start hi (h'.atomic ha) he⟩
  obtain ⟨_,v,hv,ho,hl,_,hb,_⟩ := h.drop rfl
  have hc : cof y = .big z := h.data.2.1
  have hseed := seedOK_of_lhd hr.ot hc (lt_irrefl' _) ho hb hl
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
      expand (P++M) (n+2) = P++R)
    (ih : Induct (Rep P g) D) : Solved P (Rep P g) D (psi z y z) := by
  have hx := (omega_psi z hc 0).1
  apply solved_seq hn hr hx _ ih
  intro n
  obtain ⟨j,R,hj,hq,he⟩ := hs n
  have ho := omega_ot hr.ot hx j
  rw [(omega_psi _ hc _).2] at ho
  rw [hd,he,(omega_psi _ hc _).2]
  exact ⟨_,⟨_,_,hq,rfl,rfl⟩,ho.1,(psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hi hj⟩)).le,ho.2⟩

theorem prefix_le {D E : trio.State} (he : E.1 = D.1 ++ L) : rank D ≤ rank E := by
  by_cases hl : L = []
  · rw [hl,List.append_nil] at he
    exact le_of_eq (congrArg rank (Subtype.ext he.symm))
  exact (Peel.lex.mpr (by rw [he];exact TRIO.seqlex_prefix hl _)).le

theorem Between.state (hn : D.1 ≠ []) (h : Between D.1 R n) :
    ∃ E : trio.State, E.1 = R ∧ rank (trio.step D n) ≤ rank E ∧ rank E < rank D := by
  obtain ⟨U,V,hu,hv⟩ := h
  obtain ⟨E,he⟩ := Groups.prefix_state (E := trio.step D (n+2)) hv
  refine ⟨E,he,(BMRank.le (expansion_reach D (Nat.le_succ n))).trans (prefix_le (he.trans hu)),
    lt_of_le_of_lt (prefix_le (L := V) (E := trio.step D (n+2)) ?_) (BMRank.decrease ⟨hn,_,rfl⟩)⟩
  rw [he];exact hv

theorem Wall.solve (h : Wall g z 1 M y) (hd : D.1 = P++M)
    (hn : D.1 ≠ []) (hr : Roots D.1 (psi z y z)) (ih : Induct (Rep P g) D) :
    Solved P (Rep P g) D (psi z y z) := by
  have hc := (omega_psi z h.limit 0).1
  have pick (n : Nat) : ∃ (E : trio.State) (j : Nat), n < j ∧ rank (trio.step D n) ≤ rank E ∧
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
    exact ⟨B,hl.trans_lt ((Woods.tree_lt ht hu).mpr (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h.inc hk⟩))),hh,_,hu,hv⟩
  intro t ht hl
  obtain ⟨n,hg⟩ := Normal.omega_above hr.ot hc ht hl
  obtain ⟨E,j,hj,_,hh,_,hu⟩ := pick (n+1)
  rw [(omega_psi _ h.limit _).2] at hg
  exact ⟨E,hh,_,hu,hg.trans (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h.inc hj⟩))⟩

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
    (hf : Link z x b r y) (hd : D.1 = P ++ (L ++ block r 1 M))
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
  | tag ht => exact (ht.wall hp hf).solve hd hn hr ih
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
    ⟨_,_,⟨_,_,_,_,_,rfl,rfl,hf,(ht.child hm 1).1,isOT_app_left hot⟩,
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


theorem resolve (s : After.Base P g) (h : Rep P g D.1 t) (ho : isOT t = true) :
    Solved P (Rep P g) D t := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing t with
  | h D rec =>
    have ih : Induct (Rep P g) D := fun E he _ hg hx => (rec E (BMRank.rank_lt_iff.mp he) hg hx).1
    have hr := (h.data s D.2 ho).2.2
    obtain ⟨_,_,⟨L,x,b,M,y,rfl,rfl,hf,ht,hot⟩,hd,rfl⟩ := h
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
        exact positive s.seed.atomic hp ⟨_,_,_,_,_,rfl,rfl,hg,hv,hn⟩ hh hd hr ih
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
end Ytosk.Inverse.Mountain
