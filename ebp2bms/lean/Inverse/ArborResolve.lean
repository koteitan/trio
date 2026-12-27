import Inverse.ArborFocus

namespace Ytosk.Inverse.Arbor
open Fan (to_node mass_one sky_eq)
open Weak.Upper (threshold)
open T Levels Forest
open Stack (Tree Roots)
open Principal (standard)
open Groups (liftBy lift_shift)
open Badge (Layout Floor)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open Ramp (ridge prior Edge Close Aligned Soft mass_high)
open Deep (Small Reading ground idx_lt idx_ne Fleet plain_cons tag_cons shift shift_back shift_zero shift_row shift_next shift_ground)
variable {a x y v b w u t μ η g : T} {r k d e i n s : Nat}{m : Count} {A B C L R M N P : Mat}
variable {S U : Cargo}
open Nested (upper_mono app_lt)
open Deep (nat_lt)

theorem Branch.ending (h : Branch g k (idx s) (d+1) A e y)
    (hs : standard (P ++ block s d (A ++ [(e,k+1,0)]))) :
    Ending g s d (A ++ [(e,k+1,0)]) y := by
  rcases (h.level hs).eq_or_lt with rfl|hh
  · exact .active h.active
  exact .branch h hh

theorem Branch.tag_ending (hs : Bundle g m s S) (h : Branch g k wT (d+2) A e y)
    (hk : k ≤ s) (hl : y < bound m s) (ho : isOT (app (cost m S) (upper y)) = true) :
    Ending g s d (enclose s d m S (A++[(e,k+1,0)])) (app (cost m S) (upper y)) := by
  rw [enclose,← List.cons_append,← List.append_assoc]
  exact .branch (.tag hs h hk hl ho) (by omega)

theorem Ending.tag_up (hs : Bundle g m s S) (hp : Run g wT (d+2) L x b)
    (hh : Ending g r (d+2) M y) (hf : Edge wT x b r y)
    (hr : r ≤ s) (hl : feed wT b r y < bound m s) (ho : isOT (app (cost m S) (upper (feed wT b r y))) = true) :
    Ending g s d (enclose s d m S (L ++ block r (d+2) M)) (app (cost m S) (upper (feed wT b r y))) := by
  cases hh with
  | initial h ht => exact .wall ((initial_wall h ht hp hf).tag hs hl ho)
  | ridgeCase => exact .wall ((face_wall hp hf).tag hs hl ho)
  | tag ht hn => exact .wall ((ht.wall hn hp hf).tag hs hl ho)
  | wall hh => exact .wall ((hh.up hp hf).tag hs hl ho)
  | empty =>
    rw [hf.leaf] at hl ho ⊢
    exact (Branch.leaf hp hf).tag_ending hs (by omega) hl ho
  | @branch k e A y hb hk =>
    have h' := Branch.up hp hb (Strip.mono hk) hf
    rw [block,← List.cons_append,← List.append_assoc]
    exact h'.tag_ending hs (by omega) hl ho
  | active ha => exact .active (ha.tag hs hp hf hl ho)
  | changing hc ht hm hz =>
    rw [block,← List.cons_append,← List.append_assoc,enclose,← List.cons_append,← List.append_assoc]
    exact .changing ((hc.up hp hf).tag hs hl ho) ht hm hz
  | tip htip => exact .repeating ((htip.up hp hf).tag hs hl ho)
  | repeating he => exact .repeating ((he.up hp hf).tag hs hl ho)

def Below (g : T) (n : Nat) : Prop :=
  ∀ {M : Mat}, M.length < n → ∀ {P d s y}, Body g (idx s) (d+1) M y →
    standard (P ++ block s d M) → Ending g s d M y

theorem enclosed (hs : Bundle g m s S) (h : Body g wT (d+2) M y)
    (hl : y < bound m s) (ho : isOT (app (cost m S) (upper y)) = true)
    (hst : standard (P ++ block s d (enclose s d m S M)))
    (hn : allowed m S ∨ M ≠ [])
    (ih : Below g (enclose s d m S M).length) :
    Ending g s d (enclose s d m S M) (app (cost m S) (upper y)) := by
  obtain ⟨L,x,b,N,v,rfl,rfl,hr,ht,hv⟩ := h.unpack
  by_cases hm : N = []
  · subst N
    have he : v = z := by rw [← ht.eval];rfl
    rw [he,app_z_right] at ho hl ⊢
    rw [lift_nil,List.append_nil] at hst ih hn ⊢
    generalize heq : wT = a at hr
    cases hr with
    | nil | ridgeCase | peak | mark => exact (idx_ne _ heq.symm).elim
    | root => contradiction
    | sky => exact .tag hs (hn.resolve_right (by simp))
    | @snoc _ x b w u v r _ L R M hp hg ht hot hf =>
      subst a
      have hcap : r ≤ s := by
        rw [sky_eq hf] at hl
        exact bound_le (pieces_lt hl (isOT_arg hf.parent |> fun ho => by rwa [sky_eq hf] at ho)).2
      let Q := R ++ liftBy (d+2+1) M
      have hn : standard ((P ++ block s d (enclose s d m S L)) ++ block r (d+2) Q) := by
        simpa [block,Q,enclose] using hst
      have hu := ih (M := Q) (by simp [Q,enclose];omega) (.mk hg ht hot) hn
      exact hu.tag_up hs hp hf hcap hl ho
  by_cases hz : col N (N.length-1) = (0,0,0)
  · exact .repeating (box_repeat hs hr ht hm hz hv hl ho)
  rw [enclose,← List.cons_append,← List.append_assoc]
  exact .changing ((hr.change (by omega) ht (Tower.limit_cof ht hm hz).2 hv).tag hs hl ho) ht hm hz

theorem mark_ending (h : Bundle g m s S) (hn : allowed m S)
    (hst : standard (P ++ block s d (train (d+1) (s+1) m S)))
    (ih : Below g (train (d+1) (s+1) m S).length) :
    Ending g s d (train (d+1) (s+1) m S) (cost m S) := by
  induction S using List.reverseRecOn with
  | nil =>
    obtain ⟨j,n⟩ := m
    have hn' : n = 0 := hn.resolve_right (by simp)
    subst n
    rw [cost_nil,show amount ⟨j,0⟩ = _ from amount_start j]
    simpa [train,chain,March.chain,row] using blocks_end g d s j.2
  | append_singleton S u _ =>
    obtain ⟨M,x⟩ := u
    have ht : Body g wT 0 M x := h.carry _ (List.mem_append_right _ List.mem_cons_self)
    have ho := h.ot
    rw [cost_more] at ho ⊢
    rw [train,Mountain.row_snoc,← List.append_assoc] at hst ih ⊢
    have hp : allowed m S ∨ liftBy (d+2) M ≠ [] := by
      by_cases ha : allowed m S
      · exact .inl ha
      obtain ⟨hm,hh⟩ := not_or.mp ha
      obtain rfl := not_not.mp hh
      refine .inr (List.length_pos_iff.mp ?_)
      rw [Groups.lift_length]
      exact List.length_pos_iff.mpr ((h.first.resolve_left hm) _ _ rfl)
    exact enclosed h.left (ht.lift _) (h.small _ (List.mem_append_right _ List.mem_cons_self)) ho hst hp ih

theorem Body.focus (h : Body g (idx s) (d+1) M y) (hs : standard (P ++ block s d M)) :
    Ending g s d M y := by
  induction M using (measure List.length).wf.induction generalizing P d s y with
  | h M ih =>
    obtain ⟨L,x,b,N,v,rfl,rfl,hr,ht,ho⟩ := h.unpack
    by_cases hm : N = []
    · subst N
      have hv : v = z := by rw [← ht.eval];rfl
      rw [hv,app_z_right,lift_nil,List.append_nil]
      rw [lift_nil,List.append_nil] at hs
      generalize he : idx s = a at hr
      cases hr with
      | sky => exact (idx_ne _ he).elim
      | root => simp [idx,natT] at he
      | @ridgeCase r d' m k =>
        obtain rfl : s = r := Nat.succ.inj (Strip.mono.injective he)
        exact .ridgeCase
      | @peak r d' m =>
        obtain rfl : s = r := Nat.succ.inj (Strip.mono.injective he)
        rw [chain_end]
        have hh := Branch.active (g := g) (d := d) (.peak (s := s) (m := m) rfl)
        rw [List.append_assoc,List.singleton_append] at hh
        exact .active hh
      | @mark r d' m S hb hn hc =>
        obtain rfl : s = r := Nat.succ.inj (Strip.mono.injective he)
        exact mark_ending ⟨hb,hc⟩ hn hs (by
          intro M hm P d s y h hs
          apply ih _ _ h hs
          simp [lift_nil];exact hm)
      | nil => exact .empty
      | @snoc _ x b w u v r _ L R M hp hg ht hot hf =>
        subst a
        let Q := R ++ liftBy (d+1+1) M
        have hh : Body g (idx r) (d+1+1) Q (app u v) := .mk hg ht hot
        have hn : standard ((P ++ block s d L) ++ block r (d+1) Q) := by
          simpa [block,Q] using hs
        have hu := ih Q (by change Q.length < ((L ++ (d+1,r+1,0)::Q) ++ liftBy (d+1) []).length; simp; omega) hh hn
        change Ending g s d (L ++ block r (d+1) Q) (feed (idx s) b r (app u v))
        generalize hy : app u v = y' at hu hf ⊢
        clear hh hn
        unfold Q at hu ⊢
        generalize R ++ liftBy (d+1+1) M = Z at hu hs ⊢
        cases hu with
        | initial h ht => exact .wall (initial_wall h ht hp hf)
        | ridgeCase => exact .wall (face_wall hp hf)
        | tag ht hn => exact .wall (ht.wall hn hp hf)
        | wall hh => exact .wall (hh.up hp hf)
        | empty =>
          rw [hf.leaf]
          exact (Branch.leaf hp hf).ending hs
        | @branch k e A y' hb hk =>
          have h' := Branch.up hp hb (Strip.mono hk) hf
          rw [block,← List.cons_append,← List.append_assoc]
          apply h'.ending
          simpa [block,List.append_assoc] using hs
        | active ha => exact .active (ha.up hp hf)
        | changing hc ht hm hz =>
          rw [block,← List.cons_append,← List.append_assoc]
          exact .changing (hc.up hp hf) ht hm hz
        | tip htip => exact .repeating (htip.up hp hf)
        | repeating he => exact .repeating (he.up hp hf)
    by_cases hz : col N (N.length-1) = (0,0,0)
    · exact .tip (hr.tip ht ho hm hz)
    exact .changing (hr.change (by omega) ht (Tower.limit_cof ht hm hz).2 ho) ht hm hz

#print axioms Body.focus
end Ytosk.Inverse.Arbor

namespace Ytosk.Inverse.Arbor
open Fan (to_node mass_one sky_eq)
open Weak.Upper (threshold)
open T Levels Forest
open Stack (Tree Roots)
open Principal (standard)
open Groups (liftBy lift_shift)
open Badge (Layout Floor)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open Ramp (ridge prior Edge Close Aligned Soft mass_high)
open Deep (Small Reading ground idx_lt idx_ne Fleet plain_cons tag_cons shift shift_back shift_zero shift_row shift_next shift_ground)
variable {a x y v b w u t μ η g : T} {r k d e i n s : Nat}{m : Count} {A B C L R M N P : Mat}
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
open Fan (Moving moving_solved solved_seq)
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
    obtain ⟨j,R,hj,hq,_,l,hle,he⟩ := h.move n
    obtain ⟨E,he',hl,hh⟩ := Between.state (R := P++R) (n := l) hn (by rw [hd];exact he P)
    have hl := (BMRank.le (expansion_reach D hle)).trans hl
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
  | initial h ht => exact (initial_wall h ht hp hf).solve hd hn hr ih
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

end Ytosk.Inverse.Arbor

namespace Ytosk.Inverse.Arbor
open Fan (to_node mass_one sky_eq)
open Weak.Upper (threshold)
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

#print axioms resolve
end Ytosk.Inverse.Arbor
