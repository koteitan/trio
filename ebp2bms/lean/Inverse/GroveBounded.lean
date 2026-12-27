import Inverse.GroveOrder

/-! # Descending induction with an upper bound on represented terms -/
namespace Ytosk.Inverse.Grove.Bounded
open T Levels Forest
open Principal (standard)
open Stack (Tree Roots)
open Groups (liftBy)
open Normal (feed omega_psi omega_ot block)
open Ramp (Edge)
variable {a x y v b w u t μ η g : T} {r k d e i n s m : Nat} {A B C L R M N P : Mat}
open Scheme (Induct)
open BMRank (rank)
open Graft
open Mountain (Increasing Between)
variable {D E : trio.State}
open Nested (cap_tree)
variable {H : Mat → T → Prop}

def Below (H : Mat → T → Prop) (y : T) (M : Mat) (v : T) := H M v ∧ v < y

theorem seq (hn : D.1 ≠ []) (hr : Roots D.1 y) (hc : cof y = .omega)
    (h : ∀ n, ∃ t, H (expand D.1 (n+3)) t ∧ isOT t = true ∧
      fs y (natT n) ≤ t ∧ t < y) (ih : Induct (Below H y) D) : Tree D.1 y := by
  refine (Fan.solved_seq (P:=[]) hn hr hc ?_ ih).1
  intro n
  obtain ⟨t,ht,ho,hl⟩ := h n
  exact ⟨_,⟨ht,hl.2⟩,ho,hl⟩

theorem active (hp : Run g z 1 L x b) (h : Active g r 1 M y)
    (hf : Edge z x b r y) (hd : D.1 = P++L++M)
    (hr : Roots D.1 (psi z (feed z b r y) z)) (ih : Induct (Below (Rep P g) (psi z (feed z b r y) z)) D) :
    Tree D.1 (psi z (feed z b r y) z) := by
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
  apply seq hn hr hw.cof_omega _ ih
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

theorem branch (h : Branch g k z 1 A e y) (ha : Atomic P)
    (hd : D.1 = P++A++[(e,k+1,0)]) (hr : Roots D.1 (psi z y z)) (ih : Induct (Below (Rep P g) (psi z y z)) D) :
    Tree D.1 (psi z y z) := by
  obtain ⟨rfl,hh⟩ := h.root_level ha (hd ▸ D.2)
  obtain ⟨_,v,hv,ho,hl,hb⟩ := h.drop rfl
  have hc : cof y = .big z := h.data.2.1
  have hseed := hl.soft.seed hr.ot hc le_rfl ho hb
  have hx : Rep P g (P++A) (psi z v z) := ⟨_,_,hv.body,rfl,rfl⟩
  have lt (i : Nat) : gamS z y (psi z v z) i < psi z y z :=
    (gamS_mono hr.ot hc (lt_irrefl' _) hseed i).trans
      (lhd_diag_seed hr.ot hc (lt_irrefl' _) hseed i).1
  refine (cap_tree hd hh hc hr hseed ⟨hx,lt 0⟩ ?_ ih).1
  intro i ht
  refine ⟨?_,lt (i+1)⟩
  rw [gamS,List.append_assoc]
  exact ⟨_,_,h.fill_zero ht (by cases i <;>simp [gamS])
    (isOT_diag_seed hr.ot hc (lt_irrefl' _) hseed i),rfl,rfl⟩

theorem solve_seq (hd : D.1 = P++M) (hn : D.1 ≠ []) (hr : Roots D.1 (psi z y z))
    (hc : cof y = .omega) (hi : Increasing y)
    (hs : ∀ n, ∃ j R, n < j ∧ Body g z 1 R (fs y (natT j)) ∧
      expand (P++M) (n+3) = P++R)
    (ih : Induct (Below (Rep P g) (psi z y z)) D) :
    Tree D.1 (psi z y z) := by
  have hx := (omega_psi z hc 0).1
  apply seq hn hr hx _ ih
  intro n
  obtain ⟨j,R,hj,hq,he⟩ := hs n
  have ho := omega_ot hr.ot hx j
  rw [(omega_psi _ hc _).2] at ho
  rw [hd,he,(omega_psi _ hc _).2]
  exact ⟨_,⟨_,_,hq,rfl,rfl⟩,ho.1,(psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hi hj⟩)).le,ho.2⟩

theorem wall (h : Wall g z 1 M y) (hd : D.1 = P++M)
    (hn : D.1 ≠ []) (hr : Roots D.1 (psi z y z)) (ih : Induct (Below (Rep P g) (psi z y z)) D) :
    Tree D.1 (psi z y z) := by
  have hc := (omega_psi z h.limit 0).1
  have pick (n : Nat) : ∃ (E : trio.State) (j : Nat), n+1 < j ∧ rank (trio.step D n) ≤ rank E ∧
      rank E < rank D ∧ Rep P g E.1 (psi z (fs y (natT j)) z) ∧ Tree E.1 (psi z (fs y (natT j)) z) := by
    obtain ⟨j,R,hj,hq,_,l,hle,he⟩ := h.move n
    obtain ⟨E,he',hl,hh⟩ := Between.state (R := P++R) (n := l) hn (by rw [hd];exact he P)
    have hl := (BMRank.le (expansion_reach D hle)).trans hl
    have hr' : Rep P g E.1 (psi z (fs y (natT j)) z) := ⟨_,_,hq,he',rfl⟩
    have ho := omega_ot hr.ot hc j
    rw [(omega_psi z h.limit _).2] at ho
    exact ⟨E,j,hj,hl,hh,hr',ih E hh ⟨hr',ho.2⟩ ho.1⟩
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

theorem repeating (h : Repeating g z 1 M y) (hd : D.1 = P++M)
    (hn : D.1 ≠ []) (hr : Roots D.1 (psi z y z)) (ih : Induct (Below (Rep P g) (psi z y z)) D) :
    Tree D.1 (psi z y z) := by
  apply solve_seq hd hn hr h.1.cof (fun _ _ hh => h.1.fs_mono_nat' hh) _ ih
  intro n
  obtain ⟨j,R,hj,hq,_,he⟩ := h.2 n
  exact ⟨j,R,by omega,hq,he P⟩

theorem changing (h : Changing g z 1 A e x y) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) ≠ (0,0,0)) (hd : D.1 = P++(A++liftBy e M))
    (hr : Roots D.1 (psi z y z)) (ih : Induct (Below (Rep P g) (psi z y z)) D) :
    Tree D.1 (psi z y z) := by
  rw [← List.append_assoc] at hd
  refine (Fan.moving_solved (P:=[]) ?_ ht hm hz hd hr ih).1
  refine ⟨h.pos,(omega_psi _ h.limit 0).1,?_⟩
  intro n N hg
  refine ⟨?_,(omega_ot hr.ot (omega_psi _ h.limit 0).1 _).2⟩
  rw [List.append_assoc,(omega_psi _ h.limit _).2]
  exact ⟨_,_,h.move n hg,rfl,rfl⟩

theorem positive (ha : Atomic P) (hp : Run g z 1 L x b) (hg : Body g (idx r) 2 M y)
    (hf : Edge z x b r y) (hd : D.1 = P ++ (L ++ block r 1 M))
    (hr : Roots D.1 (psi z (feed z b r y) z)) (ih : Induct (Below (Rep P g) (psi z (feed z b r y) z)) D) :
    Tree D.1 (psi z (feed z b r y) z) := by
  have hn : D.1 ≠ [] := by rw [hd];simp [block]
  have hs : standard (P ++ L ++ block r 1 M) := by rw [List.append_assoc,← hd];exact D.2
  cases hg.focus hs with
  | empty =>
    rw [hf.leaf] at hr ih ⊢
    exact branch (Branch.leaf hp hf) ha (by simpa [block] using hd) hr ih
  | branch hb hk =>
    exact branch (Branch.up hp hb (Strip.mono hk) hf) ha (by simpa [block] using hd) hr ih
  | active hv => exact active hp hv hf (by rw [List.append_assoc];exact hd) hr ih
  | initial h ht => exact wall (h.wall ht hp hf) hd hn hr ih
  | ridgeCase => exact wall (face_wall hp hf) hd hn hr ih
  | tag ht hne => exact wall (ht.wall hne hp hf) hd hn hr ih
  | wall hw => exact wall (hw.up hp hf) hd hn hr ih
  | changing hc ht hm hz =>
    exact changing (hc.up hp hf) ht hm hz (by simpa [block] using hd) hr ih
  | tip ht => exact repeating (ht.up hp hf) hd hn hr ih
  | repeating hh => exact repeating (hh.up hp hf) hd hn hr ih

theorem successor (s : Weak.Base P g) (hf : Run g z 1 L w b)
    (ht : Tree M y) (hot : isOT (app w y) = true) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (hd : D.1 = P ++ L ++ liftBy 1 M) (hr : Roots D.1 (wrap b y))
    (ih : Induct (Below (Rep P g) (wrap b y)) D) :
    Tree D.1 (wrap b y) := by
  have ha := s.atomic
  have hn : D.1 ≠ [] := by rw [hd];simp [ha.1]
  have hd' : D.1 = graft (P++L) M := hd
  have hi : SInvX (graft (P++L) M) := hd' ▸ (sInvX_std' D.2.1).resolve_left D.2.2
  have he := Graft.zero_step (hf.atomic ha) hi hm hz
  have hx := Groups.successor ht hm hz
  have hc : (trio.step D 1).1 = P ++ L ++ liftBy 1 (expand M 1) := by
    change expand D.1 _ = _
    rw [hd,Woods.single _ _ hm]
  let t := wrap b (evaluate (expand M 1))
  rw [hx,← app_assoc] at hot
  have hp : Rep P g (trio.step D 1).1 t :=
    ⟨_,_,.mk hf (ht.child hm 1).1 (isOT_app_left hot),
      by rw [← List.append_assoc];exact hc,rfl⟩
  have hl : rank (trio.step D 1) < rank D := BMRank.decrease ⟨hn,_,rfl⟩
  rw [hx,wrap,← app_assoc] at hr ih ⊢
  have ho : isOT t = true := ot_prefix hr.ot
  have hv := ih _ hl ⟨hp,psi_lt_psi_z_iff.mpr (.inr ⟨rfl,
    (app_lt_app_left_iff _).mpr (by decide : z < one) |> fun h => by simpa using h⟩)⟩ ho
  rw [hc] at hv
  apply Woods.by_fs D.2 hr (cof_succ_arg _ _)
  intro n
  rw [hd,fs_succ_arg]
  have ht' : Tree (graft (P++L) (expand M 0)) t := by
    rw [expand_zero_last hm hz]
    rw [expand_zero_last hm hz] at hv
    exact hv
  exact Lift.copies_tree ht' ⟨ho,_,_,rfl⟩ (hd' ▸ D.2.1) he n

theorem resolve (s : Weak.Base P g) (hg : g ≠ z)
    (hp : ∀ p ∈ summands (Snoc.arg P), head u ≤ p)
    (h : Rep P g D.1 t) (ho : isOT t = true)
    (hl : t ≤ psi z (app g u) z) : Tree D.1 t := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing t with
  | h D rec =>
    have ih : Induct (Below (Rep P g) t) D :=
      fun E he _ hh hx => rec E (BMRank.rank_lt_iff.mp he) hh.1 hx (hh.2.le.trans hl)
    have hr := data s hg hp h D.2 ho hl
    obtain ⟨_,_,hb,hd,rfl⟩ := h
    obtain ⟨L,x,b,M,y,rfl,rfl,hf,ht,hot⟩ := hb.unpack
    by_cases hm : M = []
    · subst M
      have he : y = z := by rw [← ht.eval];rfl
      rw [lift_nil,List.append_nil] at hd
      rw [he,app_z_right] at hr ih ⊢
      cases hf with
      | root =>
        rw [List.append_nil] at hd
        exact hd.symm ▸ s.tree
      | snoc hp hg hv hn hh =>
        exact positive s.atomic hp (.mk hg hv hn) hh hd hr ih
    by_cases hz : col M (M.length-1) = (0,0,0)
    · rw [← List.append_assoc] at hd
      exact successor s hf ht hot hm hz hd hr ih
    exact changing (hf.change (by decide) ht (Tower.limit_cof ht hm hz).2 hot) ht hm hz hd hr ih

#print axioms resolve
end Ytosk.Inverse.Grove.Bounded
