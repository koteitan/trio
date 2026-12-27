import Inverse.BadgeGaps
/-! # Normalization at a finite node whose first child contributes Omega_omega -/
namespace Ytosk.Inverse.Mountain
open T Levels Forest
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
variable {a x y v b w u t p q μ η : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}


abbrev pile (n : Nat) := mulT Lift.W n
def Pile (b : T) : Prop := ∃ n, b = pile (n+1)
def Beyond (b y : T) := ∃ t, y = app b t ∧ t ≠ z ∧ t < Lift.W

theorem Pile.ot (h : Pile b) : isOT b = true := by
  obtain ⟨n,rfl⟩ := h
  exact isOT_mulT (by decide : isOT Lift.W = true) ⟨_,_,rfl⟩ _

theorem Pile.ge (h : Pile b) : Lift.W ≤ b := by
  obtain ⟨n,rfl⟩ := h
  exact le_app_self _ _

theorem Pile.ne (h : Pile b) : b ≠ z :=
  fun he => (show Lift.W ≠ z by decide) ((h.ge.trans_eq he).antisymm (z_le _))

theorem Pile.mem (h : Pile b) : ∀ q ∈ summands b, q = Lift.W := by
  obtain ⟨n,rfl⟩ := h
  exact summands_mulT ⟨_,_,rfl⟩ _

theorem Pile.nodeOT (h : Pile b) (ha : isOT a = true) : isOT (psi a b z) = true := by
  refine isOT_psi_iff.mpr ⟨ha,h.ot,rfl,z_le _,?_⟩
  intro q hq
  apply lt_of_lt_of_le _ h.ge
  obtain ⟨n,rfl⟩ := h
  have hh : ∀ q ∈ comps z Lift.W, q < Lift.W := by decide
  exact hh _ (comps_mono (z_le _) (comps_mulT _ _ hq))

structure Mass (b : T) : Prop where
  ot : isOT b = true
  ge : Lift.W ≤ b
  mem : ∀ q ∈ summands b, Lift.W ≤ q

theorem Mass.ne (h : Mass b) : b ≠ z :=
  fun he => (show Lift.W ≠ z by decide) ((h.ge.trans_eq he).antisymm (z_le _))

theorem Pile.mass (h : Pile b) : Mass b :=
  ⟨h.ot,h.ge,fun _ hq => (h.mem _ hq).symm.le⟩

theorem no_pile (h : Beyond b y) : ¬ Mass y := by
  obtain ⟨t,rfl,hn,hl⟩ := h
  intro hp
  have he := hp.mem (head t) (by
    rw [summands_app];apply List.mem_append_right
    cases t with
    | z => contradiction
    | psi => exact List.mem_cons_self)
  exact hl.not_ge (he.trans (head_le_self t))

/-- Erasing a leading block of markers has the same effect as starting at zero. -/
theorem reset (ha : a < idx r) (hy : b < y) : feed a b r y = feed a z r y := by
  have hh : Om a < node r y := psi_lt_psi_z_iff.mpr (.inl ha)
  rw [feed,feed,step,step,if_pos ⟨hy,hh⟩,if_pos ⟨(z_le _).trans_lt hy,hh⟩]

structure Link (a x b : T) (r : Nat) (y : T) : Prop where
  plain : b = z → a < idx r → y < Lift.W
  cases : Frame a x b r y ∨ (Mass b ∧ a < idx r ∧ Beyond b y ∧ Frame a x z r y)

theorem above (h : Beyond b y) : b < y := by
  obtain ⟨t,rfl,hn,_⟩ := h
  exact lt_app_of hn

theorem in_between (h : Beyond b y) (hl : v < y) (hh : b < v) : Beyond b v := by
  obtain ⟨u,rfl,_,hu⟩ := h
  obtain ⟨t,he,hv,ht⟩ := between_app (A := b) (x := z) (by simpa using hh) hl.le
  exact ⟨t,he,hv.ne',ht.trans_lt hu⟩

theorem fsD_high (h : Beyond b y) (hs : isSucc y = false)
    (hn : η ≠ z) : b < fsD y η := by
  obtain ⟨t,rfl,ht,_⟩ := h
  rw [isSucc_app _ ht] at hs
  rw [fsD_app _ ht];exact lt_app_of (LB.fsD_ne_z_of hn ht hs)

theorem fs_high (h : Beyond b y) (hc : cof y = .omega) (n : Nat) :
    b < fs y (natT (n+1)) := by
  obtain ⟨t,rfl,ht,_⟩ := h
  rw [cof_app _ ht] at hc
  rw [fs_app _ ht];exact lt_app_of (Normal.omega_pos hc _)

theorem append_ne_W (b : T) (r : Nat) (y : T) : ¬ Mass (app b (node r y)) := by
  intro hp
  exact (Normal.small_node r y).not_ge (hp.mem _ (by
    rw [summands_app];exact List.mem_append_right _ List.mem_cons_self))

namespace Link
variable (h : Link a x b r y)
include h

theorem child : isOT (node r y) = true :=
  h.cases.elim Frame.child fun hv => hv.2.2.2.child

theorem raw : isOT (app x (node r y)) = true :=
  h.cases.elim Frame.raw fun hv => hv.2.2.2.raw

theorem parent : isOT (psi a (feed a b r y) z) = true := by
  rcases h.cases with hf|⟨hb,ha,hy,hf⟩
  · exact hf.parent
  rw [reset ha (above hy)];exact hf.parent

theorem below (hy : Mass y) : Frame a x b r y :=
  h.cases.resolve_right (fun hv => no_pile hv.2.2.1 hy)

theorem not_mark : ¬ Mass (feed a b r y) := by
  rcases step_cases (a := a) (b := b) h.child with ⟨w,hw⟩|⟨he,hz,hn,hl,hu⟩
  · rw [feed,hw];exact append_ne_W _ _ _
  rw [feed,he]
  rcases h.cases with hf|⟨_,_,hy,_⟩
  · obtain ⟨hb,ha,_⟩ := hf.hidden hl hu hz
    exact fun hp => (h.plain hb ha).not_ge hp.ge
  exact no_pile hy

theorem replace (hc : isOT (node r v) = true) (hl : v < y)
    (hp : isOT (psi a (feed a b r v) z) = true) : Link a x b r v := by
  refine ⟨fun hb ha => hl.trans (h.plain hb ha),?_⟩
  rcases h.cases with hf|⟨hb,ha,hy,hf⟩
  · exact .inl (hf.replace hc hl hp)
  rcases le_or_gt v b with hv|hv
  · refine .inl ⟨hc,hp,Normal.smaller hf.raw hc hl,?_,fun _ h => (hv.not_gt h).elim,
      fun h => (hb.ne h).elim⟩
    apply isOT_app_of hb.ot hc
    intro q hq;exact (Normal.small_node _ _).le.trans (hb.mem _ hq)
  rw [reset ha hv] at hp
  exact .inr ⟨hb,ha,in_between hy hl hv,hf.replace hc hl hp⟩

theorem tail (ht : Tail μ y) (hy : y ≠ z) (hs : isSucc y = false) :
    Tail μ (feed a b r y) := by
  rcases h.cases with hf|⟨hb,ha,hv,hf⟩
  · exact hf.tail ht hy hs
  rw [reset ha (above hv)];exact hf.tail ht hy hs

theorem pass (hy : y ≠ z) (hc : cof y = .big μ) (hl : μ < idx r)
    (ht : Tail μ y) (hn : η ≠ z) (ho : isOT (node r (fsD y η)) = true) (hs : fsD y η < y) :
    fsD (feed a b r y) η = feed a b r (fsD y η) := by
  rcases h.cases with hf|⟨hb,ha,hv,hf⟩
  · exact hf.pass hy hc hl ht hn ho hs
  rw [reset ha (above hv),reset ha (fsD_high hv (not_succ_of_cof_big hc) hn)]
  exact hf.pass hy hc hl ht hn ho hs

theorem omega (hc : cof y = .omega) (hs : Stable y (fs y (natT (n+1)))) :
    let u := feed a b r y
    let v := fs y (natT (n+1))
    cof u = .omega ∧ Link a x b r v ∧ fs u (natT (n+1)) = feed a b r v ∧ Stable u (feed a b r v) := by
  dsimp only
  have hh := omega_ot (isOT_arg h.child) hc (n+1)
  have hv : isOT (node r (fs y (natT (n+1)))) = true := by
    rw [node,← (omega_psi _ hc _).2];exact (omega_ot h.child (omega_psi _ hc 0).1 _).1
  rcases h.cases with hf|⟨hb,ha,ht,hf⟩
  · obtain ⟨h₁,h₂,h₃⟩ := hf.omega hc hs
    exact ⟨h₁,h.replace hv hh.2 h₂.parent,h₃⟩
  obtain ⟨h₁,h₂,h₃⟩ := hf.omega hc hs
  rw [reset ha (above ht),reset ha (fs_high ht hc n)]
  exact ⟨h₁,h.replace hv hh.2 (by rw [reset ha (fs_high ht hc n)]; exact h₂.parent),h₃⟩

end Link

theorem init_append (p : T) (ht : t ≠ z) : init (app p t) = app p (init t) := by
  induction p with
  | z => rfl
  | psi a b c _ _ ih =>
    change init (psi a b (app c t)) = psi a b (app c (init t))
    rw [← ih]
    have hn : app c t ≠ z := fun h => ht (app_eq_z h).2
    cases he : app c t with
    | z => exact (hn he).elim
    | psi => rfl

theorem shape_floor (hs : Shape a y v) (ht : Beyond b y) : b ≤ v := by
  obtain ⟨p,j,u,q,rfl,rfl,_⟩ := hs
  obtain ⟨t,he,hn,_⟩ := ht
  have hh := congrArg init he
  rw [init_append _ (by simp),init_append _ hn,show init (psi j u z) = z from rfl,app_z_right] at hh
  exact le_trans ((le_app_self b (init t)).trans_eq hh.symm) (le_app_self p q)

theorem Link.low (hb : Mass b) (h : Link a x b r (app b v)) (hv : v ≠ z)
    (hl : head v < Om (succ (idx r))) : Frame a x b r (app b v) := by
  refine ⟨h.child,h.parent,h.raw,?_,?_,fun he => (hb.ne he).elim⟩
  · apply isOT_app_of hb.ot h.child
    intro q hq;exact (Normal.small_node _ _).le.trans (hb.mem _ hq)
  intro _ _ _
  have he : split (app b v) (psi (succ (idx r)) z z) = (b,v) := by
    apply split_app_of _ (.inr hl)
    intro q hq
    rw [show succ (idx r) = idx (r+1) from (Normal.idx_succ _).symm]
    exact (lt_of_lt_of_le (Normal.small_node (r+1) z) (hb.mem _ hq)).asymm
  rw [hiP,loP,he];exact ⟨rfl,hv⟩

theorem Link.drop (h : Link a x b r y) (ha : isOT a = true)
    (hc : isOT (node r v) = true) (hl : Lhd z v y) (hs : Shape (idx r) y v)
    (he : Mass v → y = app v (node k z)) (hk : natT k < idx r)
    (hco : cof y = .big (natT k)) (ht : Tail (natT k) y) (hb : v ≤ fs y z) :
    Link a x b r v ∧ Lhd z (feed a b r v) (feed a b r y) ∧
      Shape a (feed a b r y) (feed a b r v) ∧ feed a b r v ≤ fs (feed a b r y) z := by
  have hn : y ≠ z := by intro h;rw [h] at hco;contradiction
  by_cases hg : Frame a x b r y
  · obtain ⟨hf,hh,h'⟩ := hg.drop ha hc hl hs
    exact ⟨h.replace hc hl.1 hf.parent,hh,h',hg.bound hn hco hk ht hc hb⟩
  obtain ⟨hp,hu,hw,hf⟩ := h.cases.resolve_left hg
  have hv : b < v := by
    apply (shape_floor hs hw).lt_of_ne
    intro he'
    apply hg
    subst v
    rw [he hp] at h ⊢
    apply h.low hp (by simp [node])
    rw [show succ (idx r) = idx (r+1) from (Normal.idx_succ _).symm]
    change node k z < Om (idx (r+1))
    exact psi_lt_om_iff.mpr (Strip.mono (by
      by_contra! h
      exact hk.not_ge (Strip.mono.monotone (by omega))))
  obtain ⟨hf',hh,h'⟩ := hf.drop ha hc hl hs
  rw [reset hu hv,reset hu (above hw)]
  exact ⟨h.replace hc hl.1 (by rw [reset hu hv];exact hf'.parent),hh,h',
    hf.bound hn hco hk ht hc hb⟩


open Normal (state state_succ)

theorem Link.reduce (h : Link a x b r (app y one)) :
    ∃ B, Frame a x B r (app y one) ∧ feed a b r (app y one) = feed a B r (app y one) ∧
      feed a b r y = feed a B r y ∧ ∀ n, state a b r y (n+1) = state a B r y (n+1) := by
  by_cases hr : Frame a x b r (app y one)
  · exact ⟨_,hr,rfl,rfl,fun _ => rfl⟩
  obtain ⟨hb,ha,ht,hf⟩ := h.cases.resolve_left hr
  have hh := above ht
  have hl : b < y := by
    rcases lt_trichotomy b y with hl|hl|hl
    · exact hl
    · rw [← hl] at hr h
      exact (hr (h.low hb (by decide) (psi_lt_om_iff.mpr ((z_le _).trans_lt (lt_succ_self _))))).elim
    exact (hh.not_ge (succ_le_of_lt hl)).elim
  refine ⟨_,hf,reset ha hh,reset ha hl,?_⟩
  intro n
  induction n with
  | zero => rw [state_succ,state_succ];exact reset ha hl
  | succ n ih => rw [state_succ,ih,← state_succ]

theorem Link.each (h : Link a x b r (app y one)) (n : Nat) :
    Link a (app x (mulT (node r y) n)) (state a b r y n) r y := by
  obtain ⟨B,hf,_,he,hs⟩ := h.reduce
  cases n with
  | zero =>
    rw [mulT,app_z_right]
    change Link a x b r y
    have hp := hf.state_ot 0
    rw [state_succ] at hp
    exact h.replace (ot_prefix h.child) (lt_succ_self _) (by rw [he];exact hp)
  | succ n =>
    rw [hs]
    refine ⟨?_,.inl (hf.each _)⟩
    intro hz _
    rw [state_succ] at hz
    rcases step_cases (a := a) (b := state a B r y n) (hf.each n).child with ⟨p,hp⟩|⟨hp,_,hy,_⟩
    · rw [feed,hp] at hz; exact (show node r y ≠ z by simp [node]) (app_eq_z hz).2 |>.elim
    rw [feed,hp] at hz; contradiction

theorem Link.state_stable (h : Link a x b r (app y one)) (n : Nat) :
    ∃ j, (j = n+1 ∨ j = n+2) ∧ fs (feed a b r (app y one)) (natT j) = state a b r y (n+2) ∧
      Stable (feed a b r (app y one)) (state a b r y (n+2)) := by
  obtain ⟨B,hf,he,_,hs⟩ := h.reduce
  rw [he,hs]
  exact hf.state_stable n

theorem Link.next_diag (h : Link a x b r y) (hd : DiagAt u t μ (node r y))
    (hle : u ≤ μ) (hy : y ≠ z) (hs : isSucc y = false) :
    ∃ u', u' ≤ μ ∧ DiagAt u' t μ (psi a (feed a b r y) z) := by
  rcases h.cases with hf|⟨hb,ha,ht,hf⟩
  · exact hf.next_diag hd hle hy hs
  rw [reset ha (above ht)]
  exact hf.next_diag hd hle hy hs

open Normal (index index_form diag_arg stay_high)
theorem frame_diag (h : Frame a x b r y) (hs : ∀ {q}, q ≤ idx k → isOT (psi q t z) = true → SeedOK q t (idx k) (node k v))
    (hd : DiagAt u t (idx k) (node r y)) (hu : u ≤ idx k) (ht : Tail (idx k) y) (n : Nat) :
    ∃ j ≥ n, Frame a x b r (fsD y (index k t v n)) ∧
      fsD (feed a b r y) (index k t v j) = feed a b r (fsD y (index k t v n)) := by
  obtain ⟨hy,hns,hyt⟩ := diag_arg hd
  obtain ⟨u',hu',hd'⟩ := h.next_diag hd hu hy hns
  have hseed := hs hu (hd.ot_node h.child)
  have hseed' := hs hu' (hd'.ot_node h.parent)
  have hc := fsD_seed hseed hd h.child n
  change isOT (fsD (node r y) (index k t v n)) = true ∧ Lhd z (fsD (node r y) (index k t v n)) (node r y) at hc
  rw [node,fsD_psi hy hns] at hc
  have hl : fsD y (index k t v n) < y := by
    rcases psi_lt_psi_z_iff.mp hc.2.1 with he|he
    · exact (lt_irrefl _ he).elim
    exact he.2
  obtain ⟨w,hw⟩ := index_form k t v n
  have hn : index k t v n ≠ z := by simp [hw,node]
  suffices hh : ∃ j ≥ n, fsD (feed a b r y) (index k t v j) =
      feed a b r (fsD y (index k t v n)) by
    obtain ⟨j,hj,he⟩ := hh
    have hp := (fsD_seed hseed' hd' h.parent j).1
    change isOT (fsD (psi a (feed a b r y) z) (index k t v j)) = true at hp
    have hf : feed a b r y ≠ z ∧ isSucc (feed a b r y) = false := by
      rcases step_cases (a := a) (b := b) h.child with ⟨B,hB⟩|⟨he,_⟩
      · rw [feed,hB,isSucc_app _ (by simp)]
        exact ⟨fun h => (show psi (idx r) y z ≠ z by simp) (app_eq_z h).2,hd.not_succ⟩
      rw [feed,he]; exact ⟨hy,hns⟩
    obtain ⟨hn',hns'⟩ := hf
    rw [fsD_psi hn' hns',he] at hp
    exact ⟨j,hj,h.replace hc.1 hl hp,he⟩
  by_cases hx : b < y ∧ Om a < node r y ∧ loP (idx r) y = z ∧
      idx r = idx k ∧ last y = Om (succ (idx k))
  · obtain ⟨hb,hv,hz,hr,hlast⟩ := hx
    have he := h.shift hb hv hz (by rw [hr]; exact hlast) hc.1 (by
      rw [hr,hw,Om]; exact psi_lt_om_iff.mpr (lt_succ_self _)) hn
    refine ⟨n+1,by omega,?_⟩
    have hi : index k t v (n+1) = node r (fsD y (index k t v n)) := by
      rw [node,hr,hyt hlast,fsD_eq_fs hd.node.2];rfl
    rw [hi];exact he
  exact ⟨n,le_rfl,h.transfer hy hns hn hc.1 hl (fun hb hv hz =>
    stay_high ht hy hz ⟨w,hw⟩ (fun hh => hx ⟨hb,hv,hz,hh⟩))⟩

theorem Link.diagonal (h : Link a x b r y) (hs : ∀ {q}, q ≤ idx k → isOT (psi q t z) = true → SeedOK q t (idx k) (node k v))
    (hd : DiagAt u t (idx k) (node r y)) (hu : u ≤ idx k) (ht' : Tail (idx k) y) (n : Nat) :
    ∃ j ≥ n, Link a x b r (fsD y (index k t v n)) ∧
      fsD (feed a b r y) (index k t v j) = feed a b r (fsD y (index k t v n)) := by
  rcases h.cases with hf|⟨hb,ha,ht,hf⟩
  · obtain ⟨j,hj,hf',he⟩ := frame_diag hf hs hd hu ht' n
    obtain ⟨hy,hns,_⟩ := diag_arg hd
    have hc := (fsD_seed (hs hu (hd.ot_node h.child)) hd h.child n).2.1
    rw [node,fsD_psi hy hns] at hc
    exact ⟨j,hj,h.replace hf'.child
      ((psi_lt_psi_z_iff.mp hc).resolve_left (lt_irrefl _)).2 hf'.parent,he⟩
  obtain ⟨j,hj,hf',he⟩ := frame_diag hf hs hd hu ht' n
  obtain ⟨hy,hns,_⟩ := diag_arg hd
  have hc := (fsD_seed (hs hu (hd.ot_node h.child)) hd h.child n).2.1
  rw [node,fsD_psi hy hns] at hc
  obtain ⟨w,hw⟩ := index_form k t v n
  have hu' := fsD_high ht hns (show index k t v n ≠ z by simp [hw,node])
  refine ⟨j,hj,h.replace hf'.child ((psi_lt_psi_z_iff.mp hc).resolve_left (lt_irrefl _)).2 ?_,?_⟩
  · rw [reset ha hu']; exact hf'.parent
  rw [reset ha (above ht),reset ha hu'];exact he

#print axioms Link.drop
#print axioms Link.each
#print axioms Link.diagonal
end Ytosk.Inverse.Mountain
