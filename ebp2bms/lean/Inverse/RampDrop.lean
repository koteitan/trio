import Inverse.RampEdge
namespace Ytosk.Inverse.Ramp
open T Levels Forest
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open Climb (spike)
variable {a x y v b w u t μ η g q : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}

theorem mass_high (hb : Mass b) (r : Nat) : High (idx r) b := by
  refine ⟨hb.ne,fun q hq => ?_⟩
  rw [show succ (idx r) = idx (r+1) from (Normal.idx_succ _).symm]
  exact ((Normal.small_node (r+1) z).trans_le (hb.mem q hq)).asymm

theorem feed_first (ho : isOT (node r y) = true) (ha : a < idx r) (hy : b < y) :
    feed a b r y = app (hiP (idx r) y) (if loP (idx r) y = z then z else node r y) := by
  rw [reset ha hy,feed,step_first ho,if_pos ⟨(z_le _).trans_lt hy,psi_lt_psi_z_iff.mpr (.inl ha)⟩];rfl

theorem high_above (ha : a < idx r) (hy : b < y) (ho : isOT (node r y) = true) :
    High a (feed a b r y) := by
  constructor
  · intro hh
    rcases step_cases (a := a) (b := b) ho with ⟨w,hw⟩|⟨he,_,hn,_⟩
    · rw [feed,hw] at hh
      exact (show psi (idx r) y z ≠ z by simp) (app_eq_z hh).2
    rw [feed,he] at hh;contradiction
  intro q hq
  rw [feed_first ho ha hy,summands_app] at hq
  rcases List.mem_append.mp hq with hh|hh
  · exact fun h => split_fst_ge _ y _ hh (lt_trans h (om_lt_om.mpr (lt_succ_iff.mpr (succ_le_of_lt ha))))
  split at hh
  · contradiction
  rw [List.mem_singleton.mp hh,Om,psi_lt_om_iff]
  exact (succ_le_of_lt ha).not_gt

theorem feed_prefix (ha : a < idx r) (ho : isOT (node r y) = true)
    (hb : Mass b) (ht : Beyond b y) : ∃ t, feed a b r y = app b t := by
  rw [feed_first ho ha (above ht)]
  obtain ⟨t,rfl,_⟩ := ht
  rw [hiP,split_app_ge (θ := psi (succ (idx r)) z z) t (mass_high hb r).2]
  simp only [app_assoc]
  exact ⟨_,rfl⟩

theorem soft_cross (ha : a < idx r) (hb : Mass b) (hy : b < y) (hf : Frame a x z r y)
    (he : isOT (psi z b z) = true ∨ Beyond b y) (hs : Soft v y) (hv : v ≤ b) (ho : isOT (node r v) = true) :
    Soft (app b (node r v)) (feed a b r y) := by
  have ha' : isOT (app b (node r v)) = true := isOT_app_of hb.ot ho
    (fun q hq => (Normal.small_node _ _).le.trans (hb.mem q hq))
  have hl : app b (node r v) < feed a b r y := by
    have hx := frame_same (a := a) (b := b) (Ru := z) (Rw := z) ho hf.child hs.1 (z_le _)
    rw [app_z_right,app_z_right,step_append ho ha' (fun h => (hv.not_gt h).elim)] at hx
    exact hx
  refine ⟨hl,?_⟩
  intro u c hc hc' g hg
  have help : ∀ p ∈ comps u b, g ≤ p → g ≤ app b (node r v) ∨ ∃ q ∈ comps u c, g ≤ q := by
    intro p hp hgp
    rcases he with he|he
    · exact .inl (hgp.trans ((comps_lt he _ (comps_mono (z_le _) hp)).le.trans (le_app_self _ _)))
    obtain ⟨t,ht⟩ := feed_prefix ha hf.child hb he
    rw [ht] at hc'
    obtain ⟨q,rfl,_⟩ := between_app hc hc'
    exact .inr ⟨p,by rw [comps_app];exact List.mem_append_left _ hp,hgp⟩
  rw [comps_app] at hg
  rcases List.mem_append.mp hg with hg|hg
  · exact help _ hg le_rfl
  rw [node,comps] at hg
  simp only [comps,List.mem_append,List.not_mem_nil,or_false] at hg
  split at hg
  · contradiction
  simp only [List.mem_cons,List.mem_append] at hg
  rcases hg with rfl|hg1|hg2
  · exact .inl (hv.trans (le_app_self _ _))
  · rcases hv.eq_or_lt with rfl|hv
    · exact help _ hg1 le_rfl
    rcases hs.2 u b hv hy.le g hg1 with h|⟨p,hp,h⟩
    · exact .inl (h.trans (hv.le.trans (le_app_self _ _)))
    exact help _ hp h
  rw [comps_natT _ _ (comps_mono (z_le _) hg2)]
  exact .inl (z_le _)

theorem Edge.close (h : Edge a x b r y) (ha : isOT a = true) (hv : isOT (node r v) = true)
    (hh : Close (idx r) y v) : Edge a x b r v ∧ Close a (feed a b r y) (feed a b r v) := by
  rcases h.view with hf|⟨hb,hu,hy,hf,he⟩
  · obtain ⟨h',hh'⟩ := close_frame hf ha hv hh
    exact ⟨h.replace hv hh.soft.1 h'.parent,hh'⟩
  rcases lt_or_ge b v with hl|hl
  · obtain ⟨h',hh'⟩ := close_frame hf ha hv hh
    rw [reset hu hy,reset hu hl]
    exact ⟨h.replace hv hh.soft.1 (by rw [reset hu hl];exact h'.parent),hh'⟩
  have ht := Normal.smaller h.ordered hv hh.soft.1
  have hx : feed a b r v = app b (node r v) := step_append hv ht (fun e => (hl.not_gt e).elim)
  have hs := soft_cross hu hb hy hf he hh.soft hl hv
  rw [hx]
  refine ⟨h.replace hv hh.soft.1 (by rw [hx];exact hs.ot ht h.parent),
    .inr ⟨hs,high_above hu hy h.child,?_,?_⟩⟩
  · exact fun he => hb.ne (app_eq_z he).1
  intro q hq
  rw [summands_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact ((mass_high hb r).mono hu.le).2 q hq
  rw [List.mem_singleton.mp hq,Om,psi_lt_om_iff]
  exact (succ_le_of_lt hu).not_gt

theorem Edge.bound (h : Edge a x b r y) (hc : cof y = .big μ) (hl : μ < idx r)
    (ht : Tail μ y) (ho : isOT (node r v) = true) (hv : v ≤ fs y one) :
    feed a b r v ≤ fs (feed a b r y) one := by
  have hn : y ≠ z := by intro e;rw [e] at hc;contradiction
  have hp := cof_psi_pass hn hc hl
  have he := fs_ot_lt h.child (η := one) ⟨by decide,by
    rw [node,hp]
    exact psi_lt_psi_z_iff.mpr (.inl ((z_le _).trans_lt (lt_succ_self _)))⟩
  rw [node,fs_psi_pass hn hc hl] at he
  have hh := h.pass hn hc hl ht (show one ≠ z by decide)
    (by rw [fsD_eq_fs hc];exact he.1) (by rw [fsD_eq_fs hc];exact ((psi_lt_psi_z_iff.mp he.2).resolve_left (lt_irrefl _)).2)
  rw [fsD_eq_fs hc,fsD_eq_fs (show cof (feed a b r y) = .big μ from cof_step h.child hp)] at hh
  rw [hh]
  exact AT0.step_mono_child ho he.1 hv

#print axioms Edge.close
#print axioms Edge.bound
end Ytosk.Inverse.Ramp
