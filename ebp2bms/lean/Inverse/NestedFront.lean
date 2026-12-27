import Ytosk.V3Seed
import Inverse.NestedBase
import Ytosk.V3AT0StepMono

/-! # The first child whose argument exceeds psi_omega(Omega_1) -/
namespace Ytosk.Inverse.Nested
open T Levels Forest
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift)
open Badge (Layout Floor)
variable {a x y v b w u t μ η g : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}
open Scheme (Induct Solved solved_seq moving_solved cap_solved)
open BMRank (rank)
open Relation
open Graft hiding endArg
open Mountain (Increasing Between)
open Pier (endArg)
variable {D E : trio.State}

theorem increasing {t : T} (h : cof t = .omega) : Increasing t := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction t with
  | z => contradiction
  | psi a b c ia ib ic =>
    cases c with
    | psi d e f =>
      rw [fs,fs]
      exact psi_lt_psi.mpr (.inr (.inr ⟨rfl,rfl,ic h⟩))
    | z =>
      rw [cof] at h
      by_cases hb : b = z
      · rw [if_pos hb] at h
        split at h
        · contradiction
        rename_i ha
        split at h
        · contradiction
        rename_i hn
        rw [fs,fs,if_pos hb,if_pos hb,if_neg ha,if_neg hn,if_neg ha,if_neg hn]
        exact psi_lt_psi_z_iff.mpr (.inl (ia h))
      rw [if_neg hb] at h
      by_cases hs : isSucc b = true
      · exact (SuccPath.base (v := a) hb hs).fs_mono_nat n
      rw [if_neg hs] at h
      cases hc : cof b <;> rw [hc] at h <;> try contradiction
      · rw [(omega_psi _ hc _).2,(omega_psi _ hc _).2]
        exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,ib hc⟩)
      rename_i μ
      simp only at h
      split at h
      · contradiction
      rename_i hl
      rw [fs_psi_diag hb hc hl,fs_psi_diag hb hc hl]
      refine psi_lt_psi_z_iff.mpr (.inr ⟨rfl,fs_mono hc ?_⟩)
      clear ia ib ic
      induction n with
      | zero => exact z_lt_psi _ _ _
      | succ n ih => exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,fs_mono hc ih⟩)

namespace Front
def arg (y : T) := feed z z 0 y
def val (y : T) := psi z (arg y) z
def border := app endArg (node 0 endArg)

theorem before (ho : isOT (node 0 y) = true) (hh : y ≤ endArg) : arg y ≤ endArg := by
  have he : arg endArg = endArg := by decide
  exact (AT0.step_mono_child (v := z) (B := z) ho (by decide : isOT (node 0 endArg) = true) hh).trans_eq he

theorem ordered (x : T) : ∀ q ∈ summands endArg, node 0 x ≤ q := by
  intro q hq
  rw [List.mem_singleton.mp hq]
  exact (Normal.small_node _ _).le.trans (Mountain.upper_ge _)

theorem after (ho : isOT (node 0 y) = true) (hh : endArg < y) : border < arg y := by
  have he := Mountain.reset (by decide : z < idx 0) hh
  unfold arg
  rw [← he]
  exact lt_of_lt_of_le ((app_lt_app_left_iff _).mpr
    (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hh⟩))) (app_le_step ho (ordered _))

theorem bound (h : Frame z endArg z 0 y) (hl : endArg < y) :
    psi z endArg z < val y := by
  apply psi_lt_psi_z_iff.mpr
  exact .inr ⟨rfl,(le_app_self _ _).trans_lt (after h.child hl)⟩

theorem fallback (h : Frame z endArg z 0 y) (hl : y ≤ endArg) :
    Edge z endArg endArg 0 y ∧ feed z endArg 0 y = app endArg (node 0 y) := by
  have he : feed z endArg 0 y = app endArg (node 0 y) :=
    step_append h.child h.raw (fun he => (hl.not_gt he).elim)
  have hu := comps_le_step_of_ot h.parent h.child (by decide)
  have ho : isOT (psi z (feed z endArg 0 y) z) = true := by
    apply step_ot_of_le' (by decide : isOT (psi z endArg z) = true) h.child (ordered _)
    · decide
    intro _ q hq
    exact (hu q hq).trans ((before h.child hl).trans (by rw [show step z endArg (idx 0) y z = _ from he];exact le_app_self _ _))
  exact ⟨⟨⟨fun he => (show endArg ≠ z by decide) he |>.elim,
    .inl ⟨h.child,ho,h.raw,h.raw,fun _ h => (hl.not_gt h).elim,
      fun he => (show endArg ≠ z by decide) he |>.elim⟩⟩,fun _ => rfl⟩,he⟩

theorem introduce (s : After.Base P endArg) (h : Body endArg (idx 0) 2 M y)
    (hf : Frame z endArg z 0 y) :
    Rep P endArg (P ++ block 0 1 M) (psi z (feed z endArg 0 y) z) ∧
    isOT (psi z (feed z endArg 0 y) z) = true := by
  rcases lt_or_ge endArg y with hl|hl
  · rw [Mountain.reset (by decide : z < idx 0) hl]
    exact ⟨⟨_,_,(Run.front rfl h hl hf).body,rfl,rfl⟩,hf.parent⟩
  have he := (fallback hf hl).1
  exact ⟨⟨_,_,((Run.root s.seed.tree.data.2.2.ot).join h he).body,rfl,rfl⟩,he.parent⟩


def Point (P M : Mat) (t : T) := ∃ Q y, M = P ++ block 0 1 Q ∧ Body endArg (idx 0) 2 Q y ∧
  Frame z endArg z 0 y ∧ t = val y

theorem solve (hf : Frame z endArg z 0 y) (hl : endArg < y)
    (hn : D.1 ≠ []) (hr : Roots D.1 (val y)) (hc : cof (val y) = .omega)
    (ih : Induct (Rep P endArg) D)
    (h : ∀ n, ∃ E : trio.State, rank (trio.step D n) ≤ rank E ∧ rank E < rank D ∧
      ∃ t, Point P E.1 t ∧ fs (val y) (natT n) ≤ t ∧ t < val y) :
    Solved P (Rep P endArg) D (val y) := by
  obtain ⟨k,hk⟩ := fs_cof_omega _ hr.ot hc _ (by decide : isOT (psi z endArg z) = true) (bound hf hl)
  have pick (n : Nat) : ∃ E : trio.State, rank (trio.step D n) ≤ rank E ∧ rank E < rank D ∧
      ∃ t, Rep P endArg E.1 t ∧ Tree E.1 t ∧ fs (val y) (natT n) ≤ t ∧ t < val y := by
    obtain ⟨E,he,he',t,⟨Q,v,hq,hb,hf',rfl⟩,hh,ht⟩ := h (max n k)
    have hv : endArg < v := by
      have hx := hk.trans_le (((increasing hc).monotone (le_max_right n k)).trans hh)
      by_contra! hu
      exact (before hf'.child hu).not_gt ((psi_lt_psi_z_iff.mp hx).resolve_left (lt_irrefl _)).2
    have hg : Rep P endArg E.1 (val v) := ⟨_,_,(Run.front rfl hb hv hf').body,hq,rfl⟩
    exact ⟨E,(BMRank.le (expansion_reach D (le_max_left n k))).trans he,he',_,hg,
      ih E he' hg hf'.parent,((increasing hc).monotone (le_max_left n k)).trans hh,ht⟩
  apply Scheme.solved_of_cover _ hn
  · intro n
    obtain ⟨E,he,he',t,hg,ht,_⟩ := pick n
    exact ⟨E,he,he',t,hg,ht.data.2.2.ot⟩
  apply Woods.cofinal_tree hn hr
  · intro n
    obtain ⟨E,he,_,t,_,ht,_,hh⟩ := pick n
    obtain ⟨j,hj⟩ := fs_cof_omega _ hr.ot hc _ ht.data.2.2.ot hh
    obtain ⟨B,_,hb,v,_,hv,hu,hl⟩ := pick j
    exact ⟨B,he.trans_lt ((Woods.tree_lt ht hv).mpr (hj.trans_le hu)),hb,v,hv,hl⟩
  intro t ht hh
  obtain ⟨j,hj⟩ := fs_cof_omega _ hr.ot hc _ ht hh
  obtain ⟨B,_,hb,v,_,hv,hu,_⟩ := pick j
  exact ⟨B,hb,v,hv,hj.trans_le hu⟩

theorem active (h : Active endArg 0 1 M y)
    (hf : Frame z endArg z 0 y) (hl : endArg < y) (hd : D.1 = P++M)
    (hr : Roots D.1 (val y)) (ih : Induct (Rep P endArg) D) :
    Solved P (Rep P endArg) D (val y) := by
  obtain ⟨hg,k,i,e,A,t,v,u,hs,hu,hg',ht,hw⟩ := h
  obtain ⟨hy,hns,_⟩ := Normal.diag_arg hg'
  obtain ⟨u',hl',ha⟩ := hf.next_diag hg' hu hy hns
  have hseed := hs.seed hl' (ha.ot_node hr.ot)
  have hn : D.1 ≠ [] := by obtain ⟨_,_,he,_⟩ := hg;rw [hd,he];simp
  have hv : feed z z 0 y ≠ z ∧ isSucc (feed z z 0 y) = false := by
    rcases step_cases (a := z) (b := z) hf.child with ⟨B,hB⟩|⟨he,_⟩
    · rw [feed,hB,isSucc_app _ (by simp)]
      exact ⟨fun h => (show psi (idx 0) y z ≠ z by simp) (app_eq_z h).2,hg'.not_succ⟩
    rw [feed,he];exact ⟨hy,hns⟩
  apply solve hf hl hn hr ha.cof_omega ih
  intro n
  obtain ⟨j,hj,R,hq,he⟩ := hw n
  obtain ⟨l,hjl,hf',hh⟩ := Mountain.frame_diag hf (fun hu ho => hs.seed hu ho) hg' hu ht j
  have hlo := ha.fs_le_fsD (Interval.gam_lower hg'.node.2 (node k v) (hj.trans hjl))
  obtain ⟨ho,hhi⟩ := fsD_seed hseed ha hr.ot l
  have he' : fsD (psi z (feed z z 0 y) z) (gamS (idx k) t (node k v) l) =
      psi z (feed z z 0 (fsD y (Normal.index k t v j))) z := by
    rw [fsD_psi hv.1 hv.2];exact congrArg (fun t => psi z t z) hh
  rw [he'] at hlo hhi
  obtain ⟨Q,w,rfl,hr',_⟩ := hq
  refine ⟨trio.step D (n+2),BMRank.le (expansion_reach D (by omega)),BMRank.decrease ⟨hn,_,rfl⟩,
    _,⟨_,_,?_,hr'.body,hf',rfl⟩,hlo,hhi.1⟩
  change expand D.1 (n+2) = _
  rw [hd,he];rfl

theorem sequence (hf : Frame z endArg z 0 y) (hl : endArg < y) (hc : cof y = .omega)
    (hn : D.1 ≠ []) (hr : Roots D.1 (val y)) (ih : Induct (Rep P endArg) D)
    (h : ∀ n, ∃ (E : trio.State) (j : Nat) (Q : Mat), n < j ∧ rank (trio.step D n) ≤ rank E ∧ rank E < rank D ∧
      E.1 = P ++ block 0 1 Q ∧ Body endArg (idx 0) 2 Q (fs y (natT j)) ∧ Stable y (fs y (natT j))) :
    Solved P (Rep P endArg) D (val y) := by
  obtain ⟨_,j₀,_,_,_,_,_,_,hs₀⟩ := h 0
  have hx := (hf.omega hc hs₀).1
  have hv := (omega_psi z hx 0).1
  apply solve hf hl hn hr hv ih
  intro n
  obtain ⟨E,j,Q,hj,he,he',heq,ht,hs⟩ := h n
  obtain ⟨_,hf',hh,_⟩ := hf.omega hc hs
  refine ⟨E,he,he',fs (val y) (natT j),?_,(increasing hv hj).le,(omega_ot hr.ot hv j).2⟩
  rw [val,arg,(omega_psi _ hx _).2,hh]
  exact ⟨_,_,heq,ht,hf',rfl⟩

theorem changing (h : Changing endArg (idx 0) 2 A e x y) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) ≠ (0,0,0)) (hf : Frame z endArg z 0 y) (hl : endArg < y)
    (hd : D.1 = P ++ block 0 1 (A ++ liftBy e M)) (hr : Roots D.1 (val y))
    (ih : Induct (Rep P endArg) D) : Solved P (Rep P endArg) D (val y) := by
  have hn : D.1 ≠ [] := by rw [hd];simp [block]
  let L := P ++ block 0 1 A
  have hd' : D.1 = L ++ liftBy e M := by simpa [L,block] using hd
  have hs : standard (L ++ liftBy e M) := hd' ▸ D.2
  obtain ⟨_,hc⟩ := Tower.limit_cof ht hm hz
  have ho := ht.data.2.2.ot
  apply sequence hf hl h.limit hn hr ih
  intro n
  obtain ⟨hi,hi'⟩ := ht.child hm n
  obtain ⟨j,hj⟩ := Normal.omega_above ho hc hi.data.2.2.ot hi'
  let k := max n j
  have hlt := hj.trans_le ((increasing hc).monotone (Nat.succ_le_succ (le_max_right n j)))
  have hv := omega_ot ho hc (k+1)
  let B := ht.cut.descend _ hv.1 ht.cut.last .refl (hv.2.le.trans_eq ht.eval.symm)
  have hb := ht.path ht.cut.last rfl B.2.1
  rw [val_unique (evaluate_val B.1.2.1 B.1.2.2) B.2.2] at hb
  have hb0 : rank B.1 < rank ht.cut.last := (Woods.tree_lt hb (show Tree ht.cut.last.1 x from ht)).mpr hv.2
  let E : trio.State := ⟨_,Woods.down e h.pos L hs hb0.le⟩
  refine ⟨E,k+1,_,Nat.lt_succ_of_le (le_max_left n j),?_,?_,?_,h.move k hb,h.stable k⟩
  · apply le_of_lt
    rw [Peel.lex]
    change TRIO.seqlex (expand D.1 n) (L ++ liftBy e B.1.1)
    rw [hd']
    have hv := Peel.move ht.cut.last hm hz
    have hd'' := h.pos
    cases e with
    | zero => omega
    | succ e =>
      rw [(Woods.move e L (M := M) hv n).2,Woods.compare]
      exact Peel.lex.mp ((Woods.tree_lt (D := trio.step ht.cut.last n) hi hb).mpr hlt)
  · rw [Peel.lex,hd'];exact (Woods.compare _ _).mpr (Peel.lex.mp hb0)
  · simp [E,L,block]

theorem repeating (h : Repeating endArg (idx 0) 2 M y)
    (hf : Frame z endArg z 0 y) (hl : endArg < y) (hd : D.1 = P ++ block 0 1 M)
    (hr : Roots D.1 (val y)) (ih : Induct (Rep P endArg) D) :
    Solved P (Rep P endArg) D (val y) := by
  have hn : D.1 ≠ [] := by rw [hd];simp [block]
  apply sequence hf hl h.1.cof hn hr ih
  intro n
  obtain ⟨j,Q,hj,ht,hs,he⟩ := h.2 n
  refine ⟨trio.step D (n+2),j,Q,by omega,BMRank.le (expansion_reach D (by omega)),
    BMRank.decrease ⟨hn,_,rfl⟩,?_,ht,hs⟩
  change expand D.1 _ = _
  rw [hd];have hq := he (P++[(1,1,0)]);rw [List.append_assoc,List.append_assoc] at hq;exact hq

theorem wall (h : Wall endArg (idx 0) 2 M y)
    (hf : Frame z endArg z 0 y) (hl : endArg < y) (hd : D.1 = P ++ block 0 1 M)
    (hr : Roots D.1 (val y)) (ih : Induct (Rep P endArg) D) :
    Solved P (Rep P endArg) D (val y) := by
  have hn : D.1 ≠ [] := by rw [hd];simp [block]
  apply sequence hf hl h.limit hn hr ih
  intro n
  obtain ⟨j,Q,hj,ht,hs,he⟩ := h.move n
  obtain ⟨E,he',hl',hh⟩ := Between.state (R := P++block 0 1 Q) (n := n) hn
    (by rw [hd];have hq := he (P++[(1,1,0)]);rw [List.append_assoc,List.append_assoc] at hq;exact hq)
  exact ⟨E,j,Q,hj,hl',hh,he',ht,hs⟩

theorem uncut (hh : y ≠ z) (hc : cut (idx 1) y = y) : arg y = y := by
  rw [arg,feed,step,if_pos ⟨(z_le _).lt_of_ne hh.symm,psi_lt_psi_z_iff.mpr (.inl (by decide : z < idx 0))⟩,
    H,show add (idx 0) one = idx 1 from nat_succ _,hc,sub,
    if_neg (show ¬ lt (psi (idx 0) y z) (psi (idx 0) y z) = true from lt_irrefl' _),sub,add_z_right]

theorem tag (h : Bundle endArg S) (hf : Frame z endArg z 0 (app (weight S) Lift.W))
    (hl : endArg < app (weight S) Lift.W)
    (hd : D.1 = P ++ block 0 1 (row 2 1 S ++ [(2,2,1)]))
    (hr : Roots D.1 (val (app (weight S) Lift.W))) (ih : Induct (Rep P endArg) D) :
    Solved P (Rep P endArg) D (val (app (weight S) Lift.W)) := by
  have hn : D.1 ≠ [] := by rw [hd];simp [block]
  have hc : cof (app (weight S) Lift.W) = .omega := by rw [cof_app _ (by decide)];rfl
  have he : arg (app (weight S) Lift.W) = app (weight S) Lift.W := by
    apply uncut ((z_le _).trans_lt hl).ne'
    have hh : AllGe (idx 1) (app (weight S) Lift.W) := by
      apply allGe_of_summands
      intro q hq
      rw [summands_app] at hq
      rcases List.mem_append.mp hq with h|h
      · exact (lt_of_lt_of_le (Normal.small_node 1 z) (weight_mem h)).asymm
      rw [List.mem_singleton.mp h];decide
    simpa using cut_app (d := z) (by trivial) hh
  have hv : cof (val (app (weight S) Lift.W)) = .omega := by
    rw [val,he];exact (omega_psi z hc 0).1
  apply solve hf hl hn hr hv ih
  intro n
  obtain ⟨E,he',hl',hh⟩ := Between.state (R := P++Mountain.span 1 0 S (n+1) []) (n := n) hn
    (by rw [hd];simpa [block,Mountain.unitRow,List.append_assoc] using h.between P 1 0 n)
  obtain ⟨Q,x,hq,ht,ho⟩ := h.piece 1 0 n
  rw [Nat.zero_add] at ht ho
  have hx : arg (fs (app (weight S) Lift.W) (natT (n+2))) = fs (app (weight S) Lift.W) (natT (n+2)) := by
    apply uncut (Normal.omega_pos hc (n+1))
    rw [fs_app _ (by decide),Mountain.fs_W]
    exact Mountain.shelf_cut (L := S) (S := []) (r := 0) (s := n+1) (by omega)
  obtain ⟨hu,hu'⟩ := omega_ot hr.ot hv (n+2)
  refine ⟨E,hl',hh,fs (val (app (weight S) Lift.W)) (natT (n+2)),?_,(increasing hv (by omega : n < n+2)).le,hu'⟩
  rw [val,he,(omega_psi _ hc _).2,← hx] at hu ⊢
  exact ⟨Q,_,by rw [he',hq];rfl,ht.body,hf.replace ho (omega_ot (isOT_arg hf.child) hc _).2 hu,rfl⟩

open Normal (state state_succ)
theorem copies (hv : Body endArg (idx 0) 2 M v) (hf : Frame z endArg z 0 (app v one))
    (hl : endArg < v) (n : Nat) :
    Run endArg z 1 (many (block 0 1 M) (n+1)) (app endArg (mulT (node 0 v) (n+1))) (state z z 0 v (n+1)) := by
  induction n with
  | zero =>
    have he := hf.each 0
    rw [mulT,app_z_right] at he
    rw [mulT_succ',mulT,app,state_succ]
    simpa [many] using Run.front (d := 1) rfl hv hl he
  | succ n ih =>
    have he : many (block 0 1 M) (n+2) = many (block 0 1 M) (n+1) ++ block 0 1 M := by
      simp [many,List.range_succ]
    rw [he,mulT_succ',← app_assoc,state_succ]
    apply ih.join hv
    refine ⟨⟨?_,.inl (hf.each _)⟩,fun _ => rfl⟩
    intro hh
    rw [state_succ,feed] at hh
    rcases step_cases (a := z) (b := state z z 0 v n) (hf.each n).child with ⟨x,hx⟩|⟨hx,_⟩
    · rw [hx] at hh
      exact (show node 0 v ≠ z by simp [node]) (app_eq_z hh).2 |>.elim
    rw [hx] at hh
    exact ((z_le _).trans_lt hl).ne' hh |>.elim

theorem tip (s : After.Base P endArg) (h : Tip endArg 0 1 M y)
    (hf : Frame z endArg z 0 y) (hl : endArg < y) (hd : D.1 = P ++ block 0 1 M)
    (hr : Roots D.1 (val y)) (ih : Induct (Rep P endArg) D) :
    Solved P (Rep P endArg) D (val y) := by
  have hn : D.1 ≠ [] := by rw [hd];simp [block]
  obtain ⟨Q,v,rfl,hv,he⟩ := h
  rcases lt_or_ge endArg v with hh|hh
  · have hc := (omega_psi z hf.repeated.1 0).1
    apply solved_seq hn hr hc _ ih
    intro n
    obtain ⟨j,hj,he',_⟩ := hf.state_stable n
    obtain ⟨ho,ht⟩ := omega_ot hr.ot hc j
    refine ⟨_,?_,ho,(increasing hc (show n < j by omega)).le,ht⟩
    rw [hd,he,val,arg,(omega_psi z hf.repeated.1 _).2,he']
    exact ⟨_,_,(copies hv hf hh _).body,rfl,rfl⟩
  obtain rfl := hh.eq_or_lt.resolve_right (fun h => hl.not_ge (succ_le_of_lt h))
  have ht : Edge z endArg endArg 0 (app endArg one) :=
    ⟨⟨fun h => (show endArg ≠ z by decide) h |>.elim,
      .inl ⟨hf.child,by decide,hf.raw,hf.raw,fun _ _ _ => by decide,fun h => (show endArg ≠ z by decide) h |>.elim⟩⟩,fun _ => rfl⟩
  have hu : Tip endArg 0 1 M (app endArg one) := ⟨Q,_,rfl,hv,he⟩
  unfold val arg at hr ⊢
  rw [← Mountain.reset (by decide : z < idx 0) hl] at hr ⊢
  exact (hu.up (Run.root s.seed.tree.data.2.2.ot) ht).solve hd hn hr ih

theorem seed (hot : isOT (psi z t z) = true) (hc : cof t = .big z)
    (ho : isOT (psi z u z) = true) (hu : u < t) : SeedOK z t z (psi z u z) := by
  apply seedOK_of_lt_c2 hot hc (lt_irrefl' _) ho hu
  intro q hq v hv
  have he : z = q := (z_le _).eq_or_lt.resolve_right hq
  subst q
  left
  have hh : v ≤ u := by
    simp [comps] at hv
    rcases hv.2 with rfl|hv
    · exact le_rfl
    exact (comps_lt ho v hv).le
  exact hh.trans_lt (lt_fs_psi (isOT_arg hot) hc hu (comps_lt ho))
theorem parent (h : Branch endArg 0 (idx 0) 2 A e y) (ha : Atomic P)
    (hs : standard (cap (P ++ block 0 1 A) e)) :
    par (cap (P ++ block 0 1 A) e) 1 (P ++ block 0 1 A).length = some 0 := by
  let N := cap (P ++ block 0 1 A) e
  have hi : SInvX N := (sInvX_std' hs.1).resolve_left hs.2
  have hc : col N (P++block 0 1 A).length = (e,1,0) := Blocks.col_right _ [(e,1,0)] 0
  have hx : N.take (P++block 0 1 A).length = P++block 0 1 A := List.take_left
  change par N 1 _ = _
  rw [par,e1_of_col hc]
  apply h.climb_to (P := P) (d := 1) (s := 0) (z₀ := 0) rfl hx (e0_of_col hc) (Nat.lt_succ_self _)
  intro m hm
  have hh : col N P.length = (1,1,0) := by
    rw [← col_take _ (by simp [block] : P.length < (P++block 0 1 A).length),hx]
    exact Blocks.col_right _ ((1,1,0)::A) 0
  have hh' := Seat.start hi ha (Levels.front hx)
  have := hh'.prev
  cases m with
  | zero => omega
  | succ m =>
    rw [climb,if_neg (by rw [decide_eq_true_eq,e1_of_col hh];omega),hh'.parent (e0_of_col hh)]
    cases m with
    | zero => omega
    | succ m => rw [climb,if_pos (by rw [decide_eq_true_eq,hi.r01 _ hi.e00];omega)]

theorem branch (s : After.Base P endArg) (h : Branch endArg 0 (idx 0) 2 A e y)
    (hf : Frame z endArg z 0 y) (hl : endArg < y) (hd : D.1 = cap (P ++ block 0 1 A) e)
    (hr : Roots D.1 (val y)) (ih : Induct (Rep P endArg) D) :
    Solved P (Rep P endArg) D (val y) := by
  have hh := parent h s.seed.atomic (hd ▸ D.2)
  have hn : y ≠ z := ((z_le _).trans_lt hl).ne'
  have hc : cof y = .big z := h.data.2.1
  have ha : z < idx 0 := by decide
  have hu : cof (arg y) = .big z := cof_step hf.child (cof_psi_pass hn hc ha)
  obtain ⟨_,v,hv,ho,hl',hs,hb,_⟩ := h.drop (by decide)
  have hf' := (hf.drop rfl ho hl' hs).1
  let u := feed z endArg 0 v
  obtain ⟨hx,hot⟩ := introduce s hv.body hf'
  have he : endArg ≤ u ∧ u < arg y := by
    rcases lt_or_ge endArg v with h'|h'
    · unfold u
      rw [Mountain.reset ha h']
      exact ⟨((le_app_self endArg _).trans_lt (after ho h')).le,(hf.drop rfl ho hl' hs).2.1.1⟩
    unfold u
    rw [(fallback hf' h').2]
    refine ⟨le_app_self _ _,lt_of_le_of_lt ?_ (after hf.child hl)⟩
    rcases h'.eq_or_lt with rfl|h'
    · exact le_rfl
    exact ((app_lt_app_left_iff _).mpr (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h'⟩))).le
  have hseed := seed (t := arg y) hr.ot hu hot he.2
  have hgam : StrictMono (gamS z (arg y) (psi z u z)) :=
    strictMono_nat_of_lt_succ (gamS_mono hr.ot hu (lt_irrefl' _) hseed)
  obtain ⟨ht,ht'⟩ := cap_tree hd hh hu hr hseed hx (by
    intro i ht
    let η := gamS z (arg y) (psi z u z) i
    have hz : η ≠ z := by unfold η;cases i <;> simp [gamS]
    have hv' : Valid (node 0 y) η := by
      refine ⟨ht.data.2.2.ot,?_⟩
      rw [node,cof_psi_pass hn hc ha]; exact val_lt_Om1 (Tower.val ht)
    obtain ⟨ho',hs'⟩ := fs_ot_lt hf.child hv'
    rw [node,fs_psi_pass hn hc ha] at ho' hs'
    have hlt : fs y η < y := ((psi_lt_psi_z_iff.mp hs').resolve_left (lt_irrefl _)).2
    have hp := hf.pass hn hc ha h.data.2.2 hz
      (by rw [fsD_eq_fs hc];exact ho') (by rw [fsD_eq_fs hc];exact hlt)
    rw [fsD_eq_fs hc,fsD_eq_fs (show cof (feed z z 0 y) = .big z from hu)] at hp
    change fs (arg y) η = arg (fs y η) at hp
    have hu' : isOT (psi z (fs (arg y) η) z) = true :=
      isOT_diag_seed hr.ot hu (lt_irrefl' _) hseed i
    have hhi : psi z u z < psi z (fs (arg y) η) z := hgam (Nat.zero_lt_succ i)
    rw [hp] at hu' hhi
    have hh' : endArg < fs y η := by
      by_contra! he'
      exact (before ho' he').not_gt (he.1.trans_lt ((psi_lt_psi_z_iff.mp hhi).resolve_left (lt_irrefl _)).2)
    have hbody := h.fill_zero ht hz ho'
    refine ⟨_,_,(Run.front (d := 1) rfl hbody hh' (hf.replace ho' hlt hu')).body,?_,?_⟩
    · simp [block,List.append_assoc]
    · exact congrArg (fun x => psi z x z) hp) ih
  exact cap_solved (by rw [hd];simp [cap]) ht ht'

theorem first (s : After.Base P endArg) (h : Body endArg (idx 0) 2 M y)
    (hf : Frame z endArg z 0 y) (hl : endArg < y) (hd : D.1 = P ++ block 0 1 M)
    (hr : Roots D.1 (val y)) (ih : Induct (Rep P endArg) D) :
    Solved P (Rep P endArg) D (val y) := by
  cases h.focus (hd ▸ D.2 : standard (P ++ block 0 1 M)) with
  | empty => exact (not_lt_z _ hl).elim
  | @branch k e A y hb hk =>
    obtain rfl : k = 0 := by omega
    exact branch s hb hf hl (by simpa [cap,block,List.append_assoc] using hd) hr ih
  | active hv => exact active hv hf hl hd hr ih
  | tag ht => exact tag ht hf hl hd hr ih
  | wall hw => exact wall hw hf hl hd hr ih
  | changing hc ht hm hz => exact changing hc ht hm hz hf hl hd hr ih
  | tip ht => exact tip s ht hf hl hd hr ih
  | repeating hh => exact repeating hh hf hl hd hr ih

#print axioms first
end Front
end Ytosk.Inverse.Nested
