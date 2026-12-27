import Inverse.Across
import Ytosk.V3PKind

/-! # The extra case of normalization at the boundary of two triples -/
namespace Ytosk.Inverse.Ramp
open T Levels Forest
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open Climb (spike)
variable {a x y v b w u t μ η g q : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}

theorem prior_mass (r : Nat) : Mass (prior r) := by
  cases r with
  | zero => exact ⟨by decide,by decide,by decide⟩
  | succ r => exact Deep.spike_mass r

theorem prior_root (r : Nat) : isOT (psi z (prior r) z) = true := by
  cases r with
  | zero => decide
  | succ r => exact Climb.root_ot _

def Edge (a x b : T) (r : Nat) (y : T) := Link a x b r y ∨
  Mass b ∧ a < idx r ∧ Across r b y ∧ Frame a x z r y

theorem Edge.view (h : Edge a x b r y) : Frame a x b r y ∨
    Mass b ∧ a < idx r ∧ b < y ∧ Frame a x z r y ∧ (isOT (psi z b z) = true ∨ Beyond b y) := by
  rcases h with h|⟨hb,ha,hy,hf⟩
  · rcases h.cases with hf|⟨hb,ha,ht,hf⟩
    · exact .inl hf
    exact .inr ⟨hb,ha,above ht,hf,.inr ht⟩
  exact .inr ⟨hb,ha,hy.lt,hf,.inl hy.ot⟩

namespace Edge
variable (h : Edge a x b r y)
include h
theorem child : isOT (node r y) = true := h.elim Link.child fun hv => hv.2.2.2.child
theorem raw : isOT (app x (node r y)) = true := h.elim Link.raw fun hv => hv.2.2.2.raw

theorem parent : isOT (psi a (feed a b r y) z) = true := by
  rcases h with h|⟨hb,ha,hy,hf⟩
  · exact h.parent
  rw [reset ha hy.1];exact hf.parent

theorem ordered : isOT (app b (node r y)) = true := by
  rcases h.view with hf|⟨hb,_,_,hf,_⟩
  · exact hf.ordered
  exact isOT_app_of hb.ot h.child (fun q hq => (Normal.small_node _ _).le.trans (hb.mem q hq))

theorem replace (hc : isOT (node r v) = true) (hl : v < y)
    (hp : isOT (psi a (feed a b r v) z) = true) : Edge a x b r v := by
  rcases h with h|⟨hb,ha,hy,hf⟩
  · exact .inl (h.replace hc hl hp)
  rcases le_or_gt v b with hv|hv
  · have hn := hb.ne
    exact .inl ⟨fun h => (hn h).elim,.inl ⟨hc,hp,Normal.smaller hf.raw hc hl,
      isOT_app_of hb.ot hc (fun q hq => (Normal.small_node _ _).le.trans (hb.mem q hq)),
      fun _ h => (hv.not_gt h).elim,fun h => (hn h).elim⟩⟩
  rw [reset ha hv] at hp
  exact .inr ⟨hb,ha,hy.lower hv hl,hf.replace hc hl hp⟩

theorem tail (ht : Tail μ y) (hy : y ≠ z) (hs : isSucc y = false) :
    Tail μ (feed a b r y) := by
  rcases h.view with hf|⟨_,ha,hb,hf,_⟩
  · exact hf.tail ht hy hs
  rw [reset ha hb];exact hf.tail ht hy hs

theorem pass (hy : y ≠ z) (hc : cof y = .big μ) (hl : μ < idx r)
    (ht : Tail μ y) (hn : η ≠ z) (ho : isOT (node r (fsD y η)) = true) (hs : fsD y η < y) :
    fsD (feed a b r y) η = feed a b r (fsD y η) := by
  rcases h with h|⟨hb,ha,hv,hf⟩
  · exact h.pass hy hc hl ht hn ho hs
  have hg : b < fsD y η := by
    rw [fsD_eq_fs hc]
    exact hv.big hc hn (fun hh => (hl.not_ge hh).elim)
  rw [reset ha hv.1,reset ha hg];exact hf.pass hy hc hl ht hn ho hs

theorem next_diag (hd : DiagAt u t μ (node r y)) (hle : u ≤ μ) (hy : y ≠ z) (hs : isSucc y = false) :
    ∃ u', u' ≤ μ ∧ DiagAt u' t μ (psi a (feed a b r y) z) := by
  rcases h.view with hf|⟨_,ha,hb,hf,_⟩
  · exact hf.next_diag hd hle hy hs
  rw [reset ha hb];exact hf.next_diag hd hle hy hs

open Normal (index index_form diag_arg)
theorem diagonal (hs : ∀ {q}, q ≤ idx k → isOT (psi q t z) = true → SeedOK q t (idx k) (node k v))
    (hd : DiagAt u t (idx k) (node r y)) (hu : u ≤ idx k) (ht : Tail (idx k) y) (n : Nat) (hn : 0 < n) :
    ∃ j ≥ n, Edge a x b r (fsD y (index k t v n)) ∧
      fsD (feed a b r y) (index k t v j) = feed a b r (fsD y (index k t v n)) := by
  rcases h with h|⟨hb,ha,hv,hf⟩
  · obtain ⟨j,hj,hf',he⟩ := h.diagonal hs hd hu ht n
    exact ⟨j,hj,.inl hf',he⟩
  obtain ⟨j,hj,hf',he⟩ := Mountain.frame_diag hf hs hd hu ht n
  obtain ⟨hy,hns,_⟩ := diag_arg hd
  have hh := hd.ot_node hf.child
  have hc := (fsD_seed (hs hu hh) hd hf.child n).2.1
  rw [node,fsD_psi hy hns] at hc
  obtain ⟨w,hw⟩ := index_form k t v n
  have hg  := hv.diag hd hu (η := index k t v n) (by simp [hw,node]) (by
    intro hh'
    rw [hh'] at hu
    have hm : StrictMono (index k t v) :=
      strictMono_nat_of_lt_succ (gamS_mono hh hd.node.2 (hh'.le.trans hu).not_gt (hs (hh'.le.trans hu) hh))
    apply lt_of_le_of_lt _ (hm hn)
    change node r z ≤ node k v
    rcases hu.eq_or_lt with h|h
    · rw [node,node,h]
      rcases (z_le v).eq_or_lt with e|e
      · rw [e]
      exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,e⟩)).le
    exact (psi_lt_psi_z_iff.mpr (.inl h)).le)
  have h' : Edge a x b r y := .inr ⟨hb,ha,hv,hf⟩
  refine ⟨j,hj,h'.replace hf'.child ((psi_lt_psi_z_iff.mp hc).resolve_left (lt_irrefl _)).2 ?_,?_⟩
  · rw [reset ha hg];exact hf'.parent
  rw [reset ha hv.1,reset ha hg];exact he
end Edge

theorem Edge.sky (h : Edge wT x b r y) : Frame wT x b r y :=
  h.view.resolve_right fun hh => (Deep.idx_lt r).not_gt hh.2.1

theorem Edge.leaf (h : Edge a x b r z) : feed a b r z = app b (node r z) :=
  (h.view.resolve_right (fun hv => (not_lt_z _ hv.2.2.1))).leaf

theorem Edge.insert (h : Edge a x b (k+1) z) (ha : idx k ≤ a)
    (ho : isOT (node k v) = true) (hp : isOT (psi a (app b (node k v)) z) = true) :
    Edge a x b k v ∧ feed a b k v = app b (node k v) := by
  obtain ⟨hf,he⟩ := (h.view.resolve_right (fun hv => (not_lt_z _ hv.2.2.1))).insert ha ho hp
  exact ⟨.inl ⟨fun _ hl => (ha.not_gt hl).elim,.inl hf⟩,he⟩

open Normal (state state_succ)

theorem Edge.reduce (h : Edge a x b r (app y one)) :
    ∃ B, Frame a x B r (app y one) ∧ feed a b r (app y one) = feed a B r (app y one) ∧
      feed a b r y = feed a B r y ∧ ∀ n, state a b r y (n+1) = state a B r y (n+1) := by
  by_cases hr : Frame a x b r (app y one)
  · exact ⟨_,hr,rfl,rfl,fun _ => rfl⟩
  obtain ⟨hb,ha,hh,hf,_⟩ := h.view.resolve_left hr
  have hl : b < y := by
    rcases lt_trichotomy b y with hl|hl|hl
    · exact hl
    · rw [← hl] at hr h
      apply (hr _).elim
      refine ⟨h.child,h.parent,h.raw,h.ordered,?_,fun he => (hb.ne he).elim⟩
      intro _ _ _
      have ht : split (app b one) (Om (succ (idx r))) = (b,one) := by
        apply split_app_of _ (.inr (psi_lt_om_iff.mpr ((z_le _).trans_lt (lt_succ_self _))))
        intro q hq
        rw [show succ (idx r) = idx (r+1) from (Normal.idx_succ _).symm]
        exact (lt_of_lt_of_le (Normal.small_node (r+1) z) (hb.mem _ hq)).asymm
      exact ⟨congrArg Prod.fst ht,by change (split (app b one) (Om (succ (idx r)))).2 ≠ z;rw [ht];exact (show one ≠ z by decide)⟩
    exact (hh.not_ge (succ_le_of_lt hl)).elim
  refine ⟨_,hf,reset ha hh,reset ha hl,?_⟩
  intro n
  induction n with
  | zero => rw [state_succ,state_succ];exact reset ha hl
  | succ n ih => rw [state_succ,ih,← state_succ]

theorem Edge.each (h : Edge a x b r (app y one)) (n : Nat) :
    Edge a (app x (mulT (node r y) n)) (state a b r y n) r y := by
  obtain ⟨B,hf,_,he,hs⟩ := h.reduce
  cases n with
  | zero =>
    rw [mulT,app_z_right]
    change Edge a x b r y
    have hp := hf.state_ot 0
    rw [state_succ] at hp
    exact h.replace (ot_prefix h.child) (lt_succ_self _) (by rw [he];exact hp)
  | succ n =>
    rw [hs]
    refine .inl ⟨?_,.inl (hf.each _)⟩
    intro hz _
    rw [state_succ] at hz
    rcases step_cases (a := a) (b := state a B r y n) (hf.each n).child with ⟨p,hp⟩|⟨hp,_,hy,_⟩
    · rw [feed,hp] at hz; exact (show node r y ≠ z by simp [node]) (app_eq_z hz).2 |>.elim
    rw [feed,hp] at hz; contradiction

theorem Edge.state_stable (h : Edge a x b r (app y one)) (n : Nat) :
    ∃ j, (j = n+1 ∨ j = n+2) ∧ fs (feed a b r (app y one)) (natT j) = state a b r y (n+2) ∧
      Stable (feed a b r (app y one)) (state a b r y (n+2)) := by
  obtain ⟨B,hf,he,_,hs⟩ := h.reduce
  rw [he,hs]
  exact hf.state_stable n

#print axioms Edge.diagonal
#print axioms Edge.each
end Ytosk.Inverse.Ramp
