import Inverse.NormalCopies
import Ytosk.V3FrameT1

/-! # Transport of a diagonal point through normalization, including a change of index -/
namespace Ytosk.Inverse.Normal
open T Levels Forest
variable {a x y v b w u t μ η : T} {r k d e n : Nat} {A L R M : Mat}

theorem Frame.hidden (h : Frame a x b r y) (hl : b < y) (hu : Om a < node r y)
    (hz : loP (idx r) y = z) : b = z ∧ a < idx r ∧ feed a b r y = y := by
  have hb : b = z := by_contra fun hn => (h.high hn hl hu).2 hz
  subst b
  have ha : a < idx r := by
    rcases psi_lt_psi_z_iff.mp hu with ha|ha
    · exact ha
    exact ((h.first rfl hl hu ha.1).2 hz).elim
  refine ⟨rfl,ha,?_⟩
  have he := hiP_loP (idx r) y
  rw [hz] at he
  rw [feed,step_first h.child,if_pos ⟨hl,hu⟩,if_pos hz]
  exact he

theorem Frame.next_diag (h : Frame a x b r y) (hd : DiagAt u t μ (node r y))
    (hle : u ≤ μ) (hy : y ≠ z) (hs : isSucc y = false) :
    ∃ u', u' ≤ μ ∧ DiagAt u' t μ (psi a (feed a b r y) z) := by
  rcases step_cases (a := a) (b := b) h.child with ⟨B,hB⟩|⟨he,hz,_,hl,hu⟩
  · have hh : DiagAt u t μ (feed a b r y) := by
      rw [feed,hB]; exact hd.append B (by simp)
    exact ⟨u,hle,.arg hh.ne_z hh.not_succ hh⟩
  rw [feed,he]
  by_cases ht : idx r = u ∧ y = t
  · obtain ⟨rfl,rfl⟩ := ht
    exact ⟨a,((h.hidden hl hu hz).2.1.le.trans hle),
      .here hy hd.node.2 (((h.hidden hl hu hz).2.1).trans_le hle).asymm⟩
  exact ⟨u,hle,.arg hy hs (hd.arg_inv hy ht)⟩

theorem Frame.shift (h : Frame a x b r y) (hl : b < y) (hu : Om a < node r y)
    (hz : loP (idx r) y = z) (ht : last y = Om (succ (idx r)))
    (ho : isOT (node r (fsD y η)) = true)
    (he : η < Om (succ (idx r))) (hn : η ≠ z) :
    fsD (feed a b r y) (node r (fsD y η)) = feed a b r (fsD y η) := by
  have hb := (h.hidden hl hu hz).1
  subst b
  let p := init y
  have hp : y = app p (Om (succ (idx r))) := by rw [← ht]; exact (init_app_last y).symm
  have hv : fsD y η = app p η := by
    have h' : Om (succ (idx r)) = node (r+1) z := by rw [node,idx_succ (r+1)]; rfl
    rw [hp,h',fsD_app _ (by simp [node]),fsD_eq_fs (leaf_cof r.succ),leaf_fs]
  have hh : ∀ q ∈ summands p, ¬ q < Om (succ (idx r)) := by
    intro q hq
    have ht' := hiP_loP (idx r) y
    rw [hz,app_z_right] at ht'
    apply split_fst_ge _ y
    change q ∈ summands (hiP (idx r) y)
    rw [ht',hp,summands_app]; exact List.mem_append_left _ hq
  rw [hv] at ho ⊢
  rw [hp] at hl hu h ⊢
  apply frame_fsD_shift h.child ho ⟨hl,hu⟩ hh (lt_irrefl _ ) he hn
  exact (z_le _).lt_of_ne (fun e => hn (app_eq_z e.symm).2)

theorem stay_high (ht : Tail μ y) (hy : y ≠ z)
    (hz : loP (idx r) y = z) (hη : ∃ v, η = psi μ v z)
    (hne : ¬ (idx r = μ ∧ last y = Om (succ μ))) :
    loP (idx r) (fsD y η) = z := by
  rcases lt_trichotomy (idx r) μ with hl|hl|hl
  · obtain ⟨v,hv⟩ := hη
    exact ht.retain hy hz (.inr ⟨v,hv,hl⟩)
  · rcases ht with h|h
    · exact (hne ⟨hl,h⟩).elim
    exact Tail.retain (μ := z) (.inr h) hy hz
      (.inl (show z < idx r by rw [idx_succ];exact (z_le _).trans_lt (lt_succ_self _)).not_ge)
  exact ht.retain hy hz (.inl hl.not_ge)

theorem diag_arg (hd : DiagAt u t μ (node r y)) :
    y ≠ z ∧ isSucc y = false ∧ (last y = Om (succ μ) → y = t) := by
  have hn : y ≠ z := by
    intro hz
    rw [hz] at hd
    have hc := hd.cof_omega
    rw [leaf_cof] at hc; contradiction
  by_cases hh : idx r = u ∧ y = t
  · rw [hh.2]; exact ⟨hd.node.1,not_succ_of_cof_big hd.node.2,fun _ => rfl⟩
  have hy := hd.arg_inv hn hh
  refine ⟨hn,hy.not_succ,?_⟩
  intro hl
  have hc := hy.cof_omega
  rw [← init_app_last y,hl,cof_app _ (show Om (succ μ) ≠ z by simp [Om]),Om,cof_leaf] at hc
  contradiction

def index (k : Nat) (t v : T) (n : Nat) := gamS (idx k) t (node k v) n

theorem index_form (k : Nat) (t v : T) (n : Nat) : ∃ w, index k t v n = node k w := by
  cases n with
  | zero => exact ⟨v,rfl⟩
  | succ n => exact ⟨fs t (index k t v n),rfl⟩

theorem Frame.diagonal (h : Frame a x b r y) (hs : Start k d e A t v)
    (hd : DiagAt u t (idx k) (node r y)) (hu : u ≤ idx k) (ht : Tail (idx k) y) (n : Nat) :
    ∃ j ≥ n, Frame a x b r (fsD y (index k t v n)) ∧
      fsD (feed a b r y) (index k t v j) = feed a b r (fsD y (index k t v n)) := by
  obtain ⟨hy,hns,hyt⟩ := diag_arg hd
  obtain ⟨u',hu',hd'⟩ := h.next_diag hd hu hy hns
  have hseed := hs.seed hu (hd.ot_node h.child)
  have hseed' := hs.seed hu' (hd'.ot_node h.parent)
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

#print axioms Frame.next_diag
#print axioms Frame.shift
#print axioms Frame.diagonal
end Ytosk.Inverse.Normal
