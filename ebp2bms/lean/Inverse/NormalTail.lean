import Ytosk.V3LBTerm
import Inverse.NormalFrame
import Ytosk.TwoRowK
import Ytosk.V3FrameD

namespace Ytosk.Inverse.Normal
open T Levels
variable {a x y u v b s μ η : T} {r : Nat}

/-- The last summand on the active branch before a positive-level expansion. -/
def Tail (μ y : T) : Prop :=
  last y = Om (succ μ) ∨ ∃ s v, last y = psi s v z ∧ v ≠ z ∧ isSucc v = false

theorem Tail.finite (h : Tail μ y) : ∀ t, last y = psi t z z → isSucc t = true ∨ t = z := by
  intro t ht
  rcases h with h|⟨s,v,h,hv,_⟩
  · rw [ht] at h
    rw [(psi.inj h).1]; exact .inl (isSucc_succ _)
  rw [ht] at h
  exact (hv (psi.inj h).2.1.symm).elim

theorem Frame.tail (h : Frame a x b r y) (ht : Tail μ y) (hy : y ≠ z) (hs : isSucc y = false) :
    Tail μ (feed a b r y) := by
  rcases step_cases (a := a) (b := b) h.child with ⟨B,hB⟩|⟨he,_⟩
  · right; exact ⟨idx r,y,by rw [feed,hB,last_app B (by simp)];rfl,hy,hs⟩
  rw [feed,he]; exact ht

theorem Frame.drop_bound (h : Frame a x b r y) (hy : y ≠ z) (hc : cof y = .big μ)
    (hl : μ < idx r) (ht : Tail μ y) :
    feed a b r (fs y z) ≤ fs (feed a b r y) z :=
  frame_fs_le h.child hy hc hl h.ordered h.high h.first ht.finite

theorem Frame.persist (h : Frame a x b r y) (hv : fsD y η ≠ z)
    (hl : b < y) (hu : Om a < node r y) (hs : isSucc y = false) (he : η ≠ z) :
    b < fsD y η := by
  by_cases hb : b = z
  · rw [hb]; exact (z_le _).lt_of_ne (Ne.symm hv)
  obtain ⟨hh,hn⟩ := h.high hb hl hu
  have hy := hiP_loP (idx r) y
  rw [hh] at hy
  have hns : isSucc (loP (idx r) y) = false := by rw [← isSucc_app b hn,hy]; exact hs
  have hn' := LB.fsD_ne_z_of he hn hns
  conv_rhs => rw [← hy,fsD_app b hn]
  exact lt_app_left hb hn'

theorem high_tail (hy : y ≠ z) (ht : loP s y = z) :
    ¬ last y < Om (succ s) := by
  have he := hiP_loP s y
  rw [ht,app_z_right] at he
  exact split_fst_ge _ y _ (by change last y ∈ summands (hiP s y); rw [he]; exact last_mem hy)

theorem keep_high (hy : y ≠ z) (ht : loP s y = z)
    (hl : ∀ q ∈ summands (fsD (last y) η), ¬ q < Om (succ s)) :
    loP s (fsD y η) = z := by
  have he := hiP_loP s y
  rw [ht,app_z_right] at he
  have hn : last y ≠ z := by
    obtain ⟨a,b,h⟩ := last_psi_form hy
    simp [h]
  rw [← init_app_last y,fsD_app _ hn]
  apply split_snd_z_of_ge
  intro q hq
  rw [summands_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · refine split_fst_ge _ y _ ?_
    change q ∈ summands (hiP s y)
    rw [he,← init_app_last y,summands_app]; exact List.mem_append_left _ hq
  exact hl q hq

theorem Tail.retain (h : Tail μ y) (hy : y ≠ z) (ht : loP s y = z)
    (hh : ¬ s ≤ μ ∨ ∃ v, η = psi μ v z ∧ s < μ) :
    loP s (fsD y η) = z := by
  have hu := high_tail hy ht
  apply keep_high hy ht
  intro q hq
  rcases h with h|⟨a,b,h,hb,hs⟩
  · rw [h,Om,Om,psi_lt_om_iff] at hu
    rcases hh with hl|⟨v,rfl,hl⟩
    · exact (hu (lt_succ_iff.mpr (succ_le_of_lt (lt_of_not_ge hl)))).elim
    rw [h,Om,fsD,if_pos rfl,if_neg (show succ μ ≠ z by
      intro he; have := isSucc_succ μ; rw [he] at this; contradiction),if_pos (isSucc_succ _)] at hq
    rw [List.mem_singleton.mp hq,Om,psi_lt_om_iff]
    exact (succ_le_of_lt hl).not_gt
  rw [h,fsD_psi hb hs] at hq
  rw [h,Om,psi_lt_om_iff] at hu
  rw [List.mem_singleton.mp hq,Om,psi_lt_om_iff]; exact hu

theorem Frame.strict_tail (h : Frame a x b r y) (ht : Tail μ y) (hy : y ≠ z)
    (hs : isSucc y = false) (hl : μ < idx r) :
    ∃ s v, last (feed a b r y) = psi s v z ∧ v ≠ z ∧ isSucc v = false := by
  rcases step_cases (a := a) (b := b) h.child with ⟨B,hB⟩|⟨he,hz,_⟩
  · exact ⟨idx r,y,by rw [feed,hB,last_app B (by simp)];rfl,hy,hs⟩
  rw [feed,he]
  rcases ht with ht|ht
  · have hh := high_tail hy hz
    rw [ht,Om,Om,psi_lt_om_iff] at hh
    exact (hh (lt_succ_iff.mpr (succ_le_of_lt hl))).elim
  exact ht

theorem Frame.transfer (h : Frame a x b r y) (hy : y ≠ z) (hs : isSucc y = false)
    (he : η ≠ z) (hc : isOT (node r (fsD y η)) = true) (hl : fsD y η < y)
    (hkeep : b < y → Om a < node r y → loP (idx r) y = z → loP (idx r) (fsD y η) = z) :
    fsD (feed a b r y) η = feed a b r (fsD y η) := by
  have hne := LB.fsD_ne_z_of he hy hs
  have hp : FrameD a b (node r y) η := by
    refine frameD_gen h.child ?_ ?_ (fun _ => hs) (fun he => (hy he).elim)
      (fun hv hu => h.persist hne hv hu hs he) ?_ (fun _ => h.ordered)
    · rw [fsD_psi hy hs]
      exact ⟨hc,psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hl⟩)⟩
    · simp [isSucc,last,one,idx,natT]
    intro hv hu
    refine ⟨fun hn => LB.fsD_ne_z_of he hn ?_,hkeep hv hu⟩
    rw [← isSucc_app (hiP (idx r) y) hn]
    change isSucc (app (hiP (idx r) y) (loP (idx r) y)) = false
    rw [hiP_loP]; exact hs
  have hh := hp.2.2
  rw [node,fsD_psi hy hs] at hh
  exact hh

theorem Frame.pass (h : Frame a x b r y) (hy : y ≠ z) (hco : cof y = .big μ)
    (hu : μ < idx r) (ht : Tail μ y) (he : η ≠ z)
    (hc : isOT (node r (fsD y η)) = true) (hl : fsD y η < y) :
    fsD (feed a b r y) η = feed a b r (fsD y η) :=
  h.transfer hy (not_succ_of_cof_big hco) he hc hl
    (fun _ _ hlow => ht.retain hy hlow (.inl hu.not_ge))

#print axioms Frame.drop_bound
#print axioms Frame.pass
end Ytosk.Inverse.Normal
