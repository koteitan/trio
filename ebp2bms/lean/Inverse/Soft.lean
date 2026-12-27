import Inverse.DeepBase

/-! # Controlling components under a change of the leading summand

The lower argument itself can serve as a bound for some components.
One enclosing psi turns this condition into the usual Buchholz relation.
-/
namespace Ytosk.Inverse.Ramp
open T Levels Forest
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open Climb (spike)
variable {a x y v b w u t μ η g q : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}

def Soft (v y : T) := v < y ∧ ∀ u c, v < c → c ≤ y → ∀ g ∈ comps u v,
  g ≤ v ∨ ∃ q ∈ comps u c, g ≤ q

theorem soften (h : Lhd z v y) : Soft v y := by
  refine ⟨h.1,?_⟩
  intro u c hl hh g hg
  obtain ⟨q,hq,hg⟩ := h.2 u c hl hh g hg
  rcases List.mem_append.mp hq with hq|hq
  · exact .inr ⟨q,hq,hg⟩
  simp [Gc,comps] at hq
  exact .inl (hg.trans (hq.trans_le (z_le _)))

theorem Soft.psi (h : Soft v y) (a : T) : Lhd z (T.psi a v z) (T.psi a y z) := by
  refine ⟨psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h.1⟩),?_⟩
  intro u c hl hh g hg
  obtain ⟨t,w,rfl,ht,ht'⟩ := between_psi hl hh
  rcases ht.eq_or_lt with rfl|ht
  · exact ⟨g,List.mem_append_left _ (by simp only [comps,List.mem_append] at hg ⊢;left;simpa using hg),le_rfl⟩
  simp only [comps,List.mem_append,List.not_mem_nil,or_false] at hg
  split at hg
  · contradiction
  rename_i hu
  have hv : t ∈ comps u (T.psi a t w) := by simp [comps,hu]
  simp only [List.mem_cons,List.mem_append] at hg
  rcases hg with rfl|hg|hg
  · exact ⟨_,List.mem_append_left _ hv,ht.le⟩
  · rcases h.2 u t ht ht' g hg with hv'|⟨q,hq,hg'⟩
    · exact ⟨_,List.mem_append_left _ hv,hv'.trans ht.le⟩
    exact ⟨q,List.mem_append_left _ (by simp [comps,hu,hq]),hg'⟩
  exact ⟨g,List.mem_append_left _ (by simp [comps,hu,hg]),le_rfl⟩

theorem Soft.small (h : Soft v y) (hy : ∀ g ∈ comps a y, g < y) :
    ∀ g ∈ comps a v, g < v := by
  have key : ∀ n, ∀ g, size g = n → g ∈ comps a v → g < v := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro g hn hg
      by_contra! ge
      have hl : v < g := ge.lt_of_ne (by
        rintro rfl;exact (Nat.lt_irrefl _) (size_comps hg))
      obtain ⟨q,hq,hgq⟩ := (h.2 a y h.1 le_rfl g hg).resolve_left hl.not_ge
      obtain ⟨w,hw,hgw⟩ := (h.2 a g hl (hgq.trans_lt (hy _ hq)).le g hg).resolve_left hl.not_ge
      exact ge.not_gt (hgw.trans_lt (ih _ (hn ▸ size_comps hw) _ rfl (comps_trans hg w hw)))
  intro g hg
  exact key _ g rfl hg

theorem Soft.ot (h : Soft v y) (hv : isOT v = true) (ho : isOT (T.psi a y z) = true) :
    isOT (T.psi a v z) = true := isOT_psi_iff.mpr ⟨isOT_sub ho,hv,rfl,z_le _,h.small (comps_lt ho)⟩

theorem Soft.seed (h : Soft v y) (hot : isOT (T.psi a y z) = true) (hc : cof y = .big μ)
    (ha : a ≤ μ) (hv : isOT (T.psi μ v z) = true) (hb : v ≤ fs y one) :
    SeedOK a y μ (T.psi μ v z) := by
  have hlt := lt_fs_psi (isOT_arg hot) hc h.1 (comps_lt hv)
  have hs : T.psi μ v z < T.psi (succ μ) z z := psi_lt_psi_z_iff.mpr (.inl (lt_succ_self _))
  have hu : fs y (T.psi μ v z) ≤ y := (fs_lt (by unfold ValidLt;rw [hc];exact hs)).le
  have hsub : T.psi μ z z ≤ T.psi μ v z := by
    rcases (z_le v).eq_or_lt with e|l
    · rw [e]
    exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,l⟩)).le
  have he : ∀ u, u ≤ a → ∀ g ∈ comps u (T.psi μ v z),
      g ≤ v ∨ g ∈ comps u y ∧ g ∈ comps u μ ∨
      (g ∈ comps u v ∧ ∀ c, v < c → c ≤ y → ∃ t ∈ comps u c, g ≤ t) := by
    intro u uh g hg
    have hμ := (uh.trans ha).not_gt
    simp only [comps,if_neg (show ¬ lt μ u = true from hμ),List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|hg|hg
    · exact .inl le_rfl
    · refine or_iff_not_imp_left.mpr fun hn => .inr ⟨hg,fun c h1 h2 =>
        (h.2 u c h1 h2 g hg).resolve_left hn⟩
    exact .inr (.inl ⟨comps_mu (isOT_arg hot) hc hsub hs hu le_rfl hμ _ hg,hg⟩)
  refine ⟨hv,hs,psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hlt⟩),?_,?_⟩
  · intro g hg
    rcases he a le_rfl _ hg with hg|⟨hg,hg'⟩|⟨hv',hg⟩
    · exact hg.trans_lt hlt
    · by_contra! hl
      exact (Nat.lt_irrefl _) (size_comps (comps_mu (isOT_arg hot) hc hsub hs hl
        (comps_lt hot _ hg).le ha.not_gt _ hg'))
    have hγ : ∃ k, v ≤ fs y (gamS μ y z k) ∧ gamS μ y z k < T.psi μ v z := by
      rcases le_or_gt v (fs y z) with hh|hh
      · exact ⟨0,hh,z_lt_psi _ _ _⟩
      refine ⟨1,?_,psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hh⟩)⟩
      have hh' : one ≤ T.psi μ (fs y z) z := succ_le_of_lt (z_lt_psi _ _ _)
      rcases hh'.eq_or_lt with he|he
      · rw [he] at hb;exact hb
      exact hb.trans (fs_mono hc he).le
    obtain ⟨k,h1,h2⟩ := hγ
    have ho := isOT_diag_seed hot hc ha.not_gt (seedOK_z a y μ) k
    have h3 := fs_mono hc h2
    rcases h1.eq_or_lt with e|h1
    · rw [e] at hv'
      exact (comps_lt ho _ hv').trans h3
    obtain ⟨t,ht,hg'⟩ := hg _ h1 (h3.le.trans hu)
    exact hg'.trans_lt ((comps_lt ho t ht).trans h3)
  intro u c d hl hh uh g hg
  have hu' : u ≤ a := le_of_not_gt uh
  have ha' : c ∈ comps u (T.psi a c d) := by simp [comps,uh]
  rcases he u hu' _ hg with hg|⟨_,hg⟩|hg
  · exact ⟨c,List.mem_append_left _ ha',(hg.trans_lt (hlt.trans hl)).le⟩
  · exact ⟨g,List.mem_append_left _ (mem_comps_psi_arg uh (comps_mu (isOT_arg hot) hc hsub hs hl.le hh
      (hu'.trans ha).not_gt g hg)),le_rfl⟩
  obtain ⟨q,hq,hg⟩ := hg.2 c (hlt.trans hl) hh
  exact ⟨q,List.mem_append_left _ (mem_comps_psi_arg uh hq),hg⟩

def High (a v : T) := v ≠ z ∧ ∀ q ∈ summands v, ¬ q < Om (succ a)
def Close (a y v : T) := (Lhd z v y ∧ Shape a y v) ∨ (Soft v y ∧ High a y ∧ High a v)

theorem Close.soft (h : Close a y v) : Soft v y :=
  h.elim (fun hh => soften hh.1) And.left

theorem High.mono (h : High a v) (hl : b ≤ a) : High b v := by
  refine ⟨h.1,fun q hq hh => h.2 q hq (hh.trans_le ?_)⟩
  rcases hl.eq_or_lt with rfl|hl
  · exact le_rfl
  exact (om_lt_om.mpr (lt_succ_iff.mpr (succ_le_of_lt hl))).le

theorem High.lo (h : High a v) : loP a v = z := split_snd_z_of_ge h.2

theorem high_feed (h : High (idx r) y) (ha : a < idx r) (ho : isOT (node r y) = true) :
    feed a z r y = y := by
  rw [feed,step_first ho,if_pos ⟨(z_le _).lt_of_ne h.1.symm,psi_lt_psi_z_iff.mpr (.inl ha)⟩,if_pos h.lo]
  simpa [h.lo] using hiP_loP (idx r) y

theorem close_frame (h : Frame a x b r y) (ha : isOT a = true) (hv : isOT (node r v) = true)
    (hh : Close (idx r) y v) : Frame a x b r v ∧ Close a (feed a b r y) (feed a b r v) := by
  rcases hh with ⟨hl,hs⟩|⟨hs,hy,hv'⟩
  · obtain ⟨h1,h2,h3⟩ := h.drop ha hv hl hs
    exact ⟨h1,.inl ⟨h2,h3⟩⟩
  by_cases hb : b ≠ z ∨ a = idx r ∨ idx r < a
  · have he := h.append hb
    have he' : feed a b r v = app b (node r v) := by
      apply step_append hv (Normal.smaller h.ordered hv hs.1)
      intro ht hu
      obtain ⟨hl,hm⟩ := trig_mono hs.1 ht hu
      by_cases hn : b = z
      · subst b
        rcases hb with hn|hn|hn
        · contradiction
        · exact ((h.first rfl hl hm hn).2 hy.lo).elim
        exact ((show node r y < Om a from psi_lt_om_iff.mpr hn).asymm hm).elim
      exact ((h.high hn hl hm).2 hy.lo).elim
    have hl := lhd_app b (hs.psi (idx r))
    refine ⟨h.replace hv hs.1 ?_,.inl ?_⟩
    · rw [he']
      exact ot_of_lhd_frame ha (he ▸ h.parent) (Normal.smaller h.ordered hv hs.1) hl
    rw [he,he']
    exact ⟨hl,b,idx r,y,node r v,rfl,rfl,.inr (.inl ⟨v,rfl⟩)⟩
  push Not at hb
  obtain ⟨rfl,hn,hl⟩ := hb
  have hu := hl.lt_of_ne hn
  rw [high_feed hy hu h.child,high_feed hv' hu hv]
  exact ⟨h.replace hv hs.1 (by rw [high_feed hv' hu hv];exact hs.ot (isOT_arg hv) (by rw [← high_feed hy hu h.child];exact h.parent)),.inr ⟨hs,hy.mono hl,hv'.mono hl⟩⟩

#print axioms Soft.seed
#print axioms close_frame
end Ytosk.Inverse.Ramp
