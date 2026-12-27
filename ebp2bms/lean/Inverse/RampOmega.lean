import Inverse.RampDrop

/-! # Transport of a limit along the remaining levels of a ramp -/
namespace Ytosk.Inverse.Ramp
open T Levels Forest
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open Climb (spike)
variable {a x y v b w u t μ η g q : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}
open Normal (smaller stable_node)

def Aligned (a y v : T) := Stable y v ∨ High a y ∧ High a v

theorem Edge.omega (h : Edge a x b r y) (hc : cof y = .omega)
    (hs : Stable y (fs y (natT n))) (hn : 2 ≤ n) :
    let u := feed a b r y
    let v := fs y (natT n)
    cof u = .omega ∧ Edge a x b r v ∧ fs u (natT n) = feed a b r v ∧ Stable u (feed a b r v) := by
  dsimp only
  rcases h with h|⟨hb,ha,hv,hf⟩
  · cases n with
    | zero => omega
    | succ n =>
      obtain ⟨h₁,h₂,h₃⟩ := h.omega hc hs
      exact ⟨h₁,.inl h₂,h₃⟩
  have h' : Edge a x b r y := .inr ⟨hb,ha,hv,hf⟩
  obtain ⟨h₁,h₂,h₃⟩ := hf.omega hc hs
  have hg := hv.omega (isOT_arg hf.child) hc hn
  rw [reset ha hv.1,reset ha hg]
  exact ⟨h₁,h'.replace h₂.child (omega_ot (isOT_arg hf.child) hc _).2
    (by rw [reset ha hg];exact h₂.parent),h₃⟩

theorem common_frame (h : Frame a x b r y) (hc : isOT (node r v) = true)
    (hl : v < y) (hs : High (idx r) y) (ht : High (idx r) v) :
    (a < idx r ∧ feed a b r y = y ∧ feed a b r v = v) ∨
    (feed a b r y = app b (node r y) ∧ feed a b r v = app b (node r v)) := by
  by_cases hb : b ≠ z ∨ a = idx r ∨ idx r < a
  · right
    refine ⟨h.append hb,step_append hc (smaller h.ordered hc hl) ?_⟩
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
  exact .inl ⟨ha,high_feed hs ha h.child,high_feed ht ha hc⟩

theorem Edge.aligned (h : Edge a x b r y) (hc : cof y = .omega)
    (hs : Aligned (idx r) y (fs y (natT n))) (hn : 2 ≤ n) :
    let u := feed a b r y
    let v := fs y (natT n)
    cof u = .omega ∧ Edge a x b r v ∧ fs u (natT n) = feed a b r v ∧ Aligned a u (feed a b r v) := by
  dsimp only
  rcases hs with hs|⟨hy,hv⟩
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := h.omega hc hs hn
    exact ⟨h₁,h₂,h₃,.inl h₄⟩
  obtain ⟨hc',he⟩ := omega_psi (idx r) hc n
  have hh : isOT (node r (fs y (natT n))) = true := by
    rw [node,← he];exact (omega_ot h.child hc' _).1
  have hl := (omega_ot (isOT_arg h.child) hc n).2
  have same : (a < idx r ∧ feed a b r y = y ∧ feed a b r (fs y (natT n)) = fs y (natT n)) ∨
      (feed a b r y = app b (node r y) ∧ feed a b r (fs y (natT n)) = app b (node r (fs y (natT n)))) := by
    rcases h with h|⟨hb,ha,hg,hf⟩
    · rcases h.cases with h|⟨_,ha,hb,hf⟩
      · exact common_frame h hh hl hy hv
      cases n with
      | zero => omega
      | succ n =>
        rw [reset ha (above hb),reset ha (Mountain.fs_high hb hc n)]
        exact .inl ⟨ha,high_feed hy ha hf.child,high_feed hv ha hh⟩
    rw [reset ha hg.1,reset ha (hg.omega (isOT_arg hf.child) hc hn)]
    exact .inl ⟨ha,high_feed hy ha hf.child,high_feed hv ha hh⟩
  suffices hg : cof (feed a b r y) = .omega ∧
      fs (feed a b r y) (natT n) = feed a b r (fs y (natT n)) ∧
      Aligned a (feed a b r y) (feed a b r (fs y (natT n))) by
    obtain ⟨hc'',he'⟩ := omega_psi a hg.1 n
    have hp := (omega_ot h.parent hc'' n).1
    rw [he',hg.2.1] at hp
    exact ⟨hg.1,h.replace hh hl hp,hg.2⟩
  rcases same with ⟨ha,h1,h2⟩|⟨h1,h2⟩
  · rw [h1,h2];exact ⟨hc,rfl,.inr ⟨hy.mono ha.le,hv.mono ha.le⟩⟩
  rw [h1,h2,cof_app _ (by simp [node]),fs_app _ (by simp [node])]
  exact ⟨hc',congrArg (app b) he,.inl (stable_node h.ordered _)⟩

#print axioms Edge.aligned
end Ytosk.Inverse.Ramp
