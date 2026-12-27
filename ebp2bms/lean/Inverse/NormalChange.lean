import Inverse.NormalCap
import Ytosk.WfQrL3

/-! # Changes to the last summand at countable cofinality -/
namespace Ytosk.Inverse.Normal
open T Levels Forest
variable {a x y v b w u t p q : T} {r k d e i n s : Nat}

def Stable (y v : T) : Prop :=
  y ≠ z ∧ v ≠ z ∧ ∀ s, (loP s y = z ∧ loP s v = z) ∨
    (loP s y ≠ z ∧ loP s v ≠ z ∧ hiP s y = hiP s v)

theorem stable_low (p s : T) (hy : y ≠ z) (hv : v ≠ z)
    (h : head y < Om (succ s)) (g : head v < Om (succ s)) :
    loP s (app p y) ≠ z ∧ loP s (app p v) ≠ z ∧ hiP s (app p y) = hiP s (app p v) := by
  unfold Om at h g
  unfold loP hiP
  rw [WfQrL3.split_app_low h hy,WfQrL3.split_app_low g hv]
  exact ⟨fun h => hy (app_eq_z h).2,fun h => hv (app_eq_z h).2,rfl⟩

theorem stable_ground (p : T) (hy : y ≠ z) (hv : v ≠ z)
    (h : y < Om one) (g : v < Om one) : Stable (app p y) (app p v) := by
  refine ⟨fun h => hy (app_eq_z h).2,fun h => hv (app_eq_z h).2,fun s => .inr ?_⟩
  have hl : Om one ≤ Om (succ s) := by
    rcases (z_le s).eq_or_lt with he|he
    · rw [← he];exact le_rfl
    exact (om_lt_om.mpr (show succ z < succ s from
      lt_succ_iff.mpr (succ_le_of_lt he))).le
  exact stable_low p s hy hv ((head_le_self _).trans_lt (h.trans_le hl))
    ((head_le_self _).trans_lt (g.trans_le hl))

theorem stable_level (p : T) (hv : v ≠ z)
    (h : ∀ q ∈ summands v, ∃ w, q = node r w)
    (ho : isOT (app p (node r y)) = true) : Stable (app p (node r y)) (app p v) := by
  have hy : node r y ≠ z := by simp [node]
  refine ⟨fun h => hy (app_eq_z h).2,fun h => hv (app_eq_z h).2,?_⟩
  intro s
  by_cases hl : idx r < succ s
  · right
    have he : head v ∈ summands v := by cases v <;> simp_all [head,summands]
    obtain ⟨w,hw⟩ := h _ he
    exact stable_low p s hy hv (psi_lt_om_iff.mpr hl) (by rw [hw]; exact psi_lt_om_iff.mpr hl)
  have hh : ¬ node r y < Om (succ s) := fun h => hl (psi_lt_om_iff.mp h)
  left
  refine ⟨by_contra (fun hz => hl (low_of_loP ho hz)),?_⟩
  apply split_snd_z_of_ge
  intro q hq
  rw [summands_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact fun h => hh (lt_of_le_of_lt (summand_ge_of_app ho hq) h)
  obtain ⟨w,rfl⟩ := h q hq
  exact fun h => hl (psi_lt_om_iff.mp h)

theorem stable_node (ho : isOT (app b (node r y)) = true) (v : T) :
    Stable (app b (node r y)) (app b (node r v)) :=
  stable_level _ (by simp [node]) (fun _ h => ⟨v,List.mem_singleton.mp h⟩) ho

theorem Frame.same (h : Frame a x b r y) (hc : isOT (node r v) = true)
    (hl : v < y) (hs : Stable y v) :
    (feed a b r y = y ∧ feed a b r v = v) ∨ ∃ p,
      feed a b r y = app p (node r y) ∧ feed a b r v = app p (node r v) := by
  by_cases hb : b ≠ z ∨ a = idx r ∨ idx r < a
  · right
    refine ⟨b,h.append hb,step_append hc (smaller h.ordered hc hl) ?_⟩
    intro hv hu
    have ht : Om a < node r y :=
      lt_trans (show Om a < node r v from hu) (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hl⟩))
    by_cases hn : b = z
    · subst b
      rcases hb with hb|hb|hb
      · contradiction
      · obtain ⟨hh,hlo⟩ := h.first rfl ((show z < v from hv).trans hl) ht hb
        exact prefc_of_le hh hlo hv hl.le
      exact ((show node r v < Om a from psi_lt_om_iff.mpr hb).asymm hu).elim
    obtain ⟨hh,hlo⟩ := h.high hn ((show b < v from hv).trans hl) ht
    exact prehi_of_lt hh hlo hv hl
  push Not at hb
  obtain ⟨rfl,he,hle⟩ := hb
  have ha := hle.lt_of_ne he
  have he' (w : T) (hn : w ≠ z) : lt z w = true ∧ lt (psi a z z) (psi (idx r) w z) = true :=
    ⟨(z_le _).lt_of_ne hn.symm,psi_lt_psi_z_iff.mpr (.inl ha)⟩
  rw [feed,feed,step_first h.child,step_first hc,if_pos (he' y hs.1),if_pos (he' v hs.2.1)]
  rcases hs.2.2 (idx r) with ⟨hy,hv⟩|⟨hy,hv,hh⟩
  · left
    rw [if_pos hy,if_pos hv]
    constructor
    · simpa [hy] using hiP_loP (idx r) y
    simpa [hv] using hiP_loP (idx r) v
  right
  rw [if_neg hy,if_neg hv,hh]
  exact ⟨_,rfl,rfl⟩

theorem omega_psi (a : T) (hc : cof y = .omega) (i : Nat) :
    cof (psi a y z) = .omega ∧ fs (psi a y z) (natT i) = psi a (fs y (natT i)) z := by
  have hn : y ≠ z := by intro h;rw [h] at hc;contradiction
  have hs : isSucc y = false :=
    Bool.eq_false_iff.mpr fun h => by have := cof_of_isSucc h; rw [hc] at this; contradiction
  simp [cof,fs,hn,hs,hc]

theorem omega_ot (ho : isOT y = true) (hc : cof y = .omega) (i : Nat) :
    isOT (fs y (natT i)) = true ∧ fs y (natT i) < y :=
  fs_ot_lt ho ⟨isOT_natT _,by rw [hc];exact ⟨_,rfl⟩⟩

theorem Frame.omega (h : Frame a x b r y) (hc : cof y = .omega)
    (hs : Stable y (fs y (natT n))) :
    let u := feed a b r y
    let v := fs y (natT n)
    cof u = .omega ∧ Frame a x b r v ∧ fs u (natT n) = feed a b r v ∧ Stable u (feed a b r v) := by
  have hn : node r y ≠ z := by simp [node]
  obtain ⟨hc',he⟩ := omega_psi (idx r) hc n
  have hh : isOT (node r (fs y (natT n))) = true := by
    rw [node,← he];exact (omega_ot h.child hc' n).1
  have hl := (omega_ot (isOT_arg h.child) hc n).2
  suffices hg : cof (feed a b r y) = .omega ∧
      fs (feed a b r y) (natT n) = feed a b r (fs y (natT n)) ∧
      Stable (feed a b r y) (feed a b r (fs y (natT n))) by
    obtain ⟨hc'',he'⟩ := omega_psi a hg.1 n
    have hp := (omega_ot h.parent hc'' n).1
    rw [he',hg.2.1] at hp
    exact ⟨hg.1,h.replace hh hl hp,hg.2⟩
  rcases h.same hh hl hs with ⟨h1,h2⟩|⟨p,h1,h2⟩
  · rw [h1,h2];exact ⟨hc,rfl,hs⟩
  have hp := isOT_arg h.parent
  rw [h1] at hp
  rw [h1,h2,cof_app _ hn,fs_app _ hn]
  exact ⟨hc',congrArg (app p) he,stable_node hp _⟩

#print axioms Frame.omega
end Ytosk.Inverse.Normal
