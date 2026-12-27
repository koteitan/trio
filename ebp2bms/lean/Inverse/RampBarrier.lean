import Inverse.Soft

/-! # When the earlier marker is erased, the replacements stay above its value -/
namespace Ytosk.Inverse.Ramp
open T Levels Forest
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open Climb (spike)
variable {a x y v b w u t μ η g q : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}
open Normal (index index_form leaf_cof leaf_fs)
open Deep (idx_lt nat_lt)
open Nested (upper_mono)

def prior (r : Nat) := upper (node r z)
def Bounded (y : T) := ∃ s, y ≤ spike s
def Over (r : Nat) (y : T) := prior r < y ∧ Bounded y

theorem finite {m : Nat} (h : x ≤ natT m) : ∃ k, x = natT k := by
  induction m with
  | zero => exact ⟨0,h.antisymm (z_le _)⟩
  | succ m ih =>
    rcases h.eq_or_lt with he|he
    · exact ⟨_,he⟩
    rw [← idx,Normal.idx_succ] at he
    exact ih (le_of_not_gt fun hh => he.not_ge (succ_le_of_lt hh))

theorem Over.shape (h : Over r y) :
    (∃ x t, y = psi wT x t ∧ t ≠ z ∧ node r z ≤ x) ∨
    ∃ j u w, y = upper (psi (idx j) u w) ∧ node r z < psi (idx j) u w ∧ r ≤ j := by
  obtain ⟨hl,m,hu0⟩ := h
  cases y with
  | z => exact (not_lt_z _ hl).elim
  | psi a x t =>
    have hx : a = wT ∧ node r z ≤ x ∧ x ≤ node (m+1) z := by
      rcases psi_lt_psi.mp hl with h'|⟨rfl,h'⟩|⟨rfl,rfl,_⟩
      · rcases hu0.eq_or_lt with hh|hh
        · exact (h'.ne (psi.inj hh).1.symm).elim
        rcases psi_lt_psi_z_iff.mp hh with hh|⟨hh,_⟩
        · exact (h'.not_ge hh.le).elim
        exact (h'.ne hh.symm).elim
      · refine ⟨rfl,h'.le,?_⟩
        rcases hu0.eq_or_lt with hh|hh
        · exact (psi.inj hh).2.1.le
        exact ((psi_lt_psi_z_iff.mp hh).resolve_left (lt_irrefl _)).2.le
      exact ⟨rfl,le_rfl,((psi_lt_psi_z_iff.mp (hl.trans_le hu0)).resolve_left (lt_irrefl _)).2.le⟩
    obtain ⟨rfl,hx,hu⟩ := hx
    by_cases ht : t = z
    · subst t;right
      have hv := ((psi_lt_psi_z_iff.mp hl).resolve_left (lt_irrefl _)).2
      cases x with
      | z => exact (not_lt_z _ hv).elim
      | psi i u w =>
        have hh : idx r ≤ i := by
          rcases psi_lt_psi.mp hv with hh|⟨hh,_⟩|⟨hh,_⟩
          exact hh.le
          all_goals exact hh.le
        have hh' : i ≤ idx (m+1) := by
          rcases hu.eq_or_lt with h|h
          · exact (psi.inj h).1.le
          exact (psi_lt_psi_z_iff.mp h).elim LT.lt.le (fun he => he.1.le)
        obtain ⟨_|j,rfl⟩ := finite hh'
        · exact (hh.not_gt (Strip.mono (by omega : 0 < r+1))).elim
        exact ⟨j,u,w,rfl,hv,by by_contra! he;exact hh.not_gt (Strip.mono (Nat.succ_lt_succ he))⟩
    exact .inl ⟨x,t,rfl,ht,hx⟩

theorem tail_high (hl : node r z ≤ x) (hn : node r z < x ∨ t ≠ z) :
    prior r < psi wT x t := by
  rcases hl.eq_or_lt with rfl|hl
  · exact psi_lt_psi.mpr (.inr (.inr ⟨rfl,rfl,(z_le _).lt_of_ne
      (hn.resolve_left (lt_irrefl _)).symm⟩))
  exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,hl⟩))

theorem big_high (h : Over r y) (hc : cof y = .big μ) (hn : η ≠ z)
    (hp : idx r ≤ μ → node r z < η) : prior r < fs y η := by
  rcases h.shape with ⟨x,t,rfl,ht,hl⟩|⟨j,u,w,rfl,hx,hj⟩
  · change cof (app (upper x) t) = _ at hc
    rw [cof_app _ ht] at hc
    change _ < fs (app (upper x) t) _
    rw [fs_app _ ht]
    exact tail_high hl (.inr (by
      rw [← fsD_eq_fs hc];exact LB.fsD_ne_z_of hn ht (not_succ_of_cof_big hc)))
  obtain ⟨hc',hv⟩ := cof_psi_inv (by simp) hc
  rw [upper,fs_psi_pass (by simp) hc' hv]
  apply upper_mono
  have hl : idx r ≤ idx j := Strip.mono.monotone (Nat.succ_le_succ hj)
  by_cases hw : w = z
  · subst w
    by_cases hu : u = z
    · subst u
      rw [← node,leaf_cof] at hc'
      cases hc'
      rw [← node,leaf_fs]
      apply hp
      have he : r < j := hj.lt_of_ne (by rintro rfl;exact lt_irrefl _ hx)
      exact Strip.mono.monotone he
    obtain ⟨hh,hk⟩ := cof_psi_inv hu hc'
    rw [fs_psi_pass hu hh hk]
    rcases hl.eq_or_lt with e|e
    · exact psi_lt_psi_z_iff.mpr (.inr ⟨e,(z_le _).lt_of_ne (Ne.symm (by
        rw [← fsD_eq_fs hh];exact LB.fsD_ne_z_of hn hu (not_succ_of_cof_big hh)))⟩)
    exact psi_lt_psi_z_iff.mpr (.inl e)

  change cof (app (node j u) w) = _ at hc'
  rw [cof_app _ hw] at hc'
  change node r z < fs (app (node j u) w) _
  rw [fs_app _ hw]
  exact lt_of_le_of_lt (show node r z ≤ node j u from by
    rcases hl.eq_or_lt with e|e
    · rcases (z_le u).eq_or_lt with h|h
      · rw [node,node,e,h]
      exact (psi_lt_psi_z_iff.mpr (.inr ⟨e,h⟩)).le
    exact (psi_lt_psi_z_iff.mpr (.inl e)).le) (lt_app_of (by
      rw [← fsD_eq_fs hc'];exact LB.fsD_ne_z_of hn hw (not_succ_of_cof_big hc')))

theorem upper_cof (ho : isOT (upper x) = true) (hc : cof (upper x) = .omega)
    (hx : x ≠ z) (hu : x < Lift.W) (hs : isSucc x = false) : cof x = .omega := by
  rw [upper,cof,if_neg hx,if_neg (by rw [hs];decide)] at hc
  cases h : cof x with
  | big m =>
    have hl : m < wT := (lt_succ_self m).trans (om_lt_om.mp ((om_le (isOT_arg ho) h).trans_lt hu))
    rw [h] at hc
    simp [show lt m wT = true from hl] at hc
  | _ => rw [h] at hc <;> exact hc

theorem node_ge (hl : r ≤ s) : node r z ≤ psi (idx s) u w := by
  rcases hl.eq_or_lt with rfl|hl
  · exact (z_le u).eq_or_lt.elim (fun h => by rw [← h];exact le_app_self (node _ z) w)
      (fun h => (psi_lt_psi.mpr (.inr (.inl ⟨rfl,h⟩))).le)
  exact (psi_lt_psi.mpr (.inl (Strip.mono (Nat.succ_lt_succ hl)))).le

theorem omega_first (h : Over r y) (ho : isOT y = true) (hc : cof y = .omega) :
    prior r ≤ fs y (natT 1) := by
  have hb := h.2
  rcases h.shape with ⟨x,t,rfl,ht,hl⟩|⟨j,u,w,rfl,hx,hj⟩
  · change _ ≤ fs (app (upper x) t) _
    rw [fs_app _ ht]
    exact (upper_mono.monotone hl).trans (le_app_self _ _)
  let X := psi (idx j) u w
  have hn : X ≠ z := by simp [X]
  by_cases hs : isSucc X = true
  · have hh : node r z ≤ init X := le_of_not_gt (fun hh => by
      have he := succ_le_of_lt hh
      rw [succ,init_app_one hs] at he
      exact hx.not_ge he)
    change _ ≤ fs (psi wT X z) _
    rw [fs,if_neg hn,if_pos hs,count_natT,mulT,mulT,app_z_right]
    exact upper_mono.monotone hh
  have hu : X < Lift.W := by
    obtain ⟨s,he⟩ := hb
    apply lt_of_le_of_lt _ (Normal.small_node (s+1) z)
    rcases he.eq_or_lt with he|he
    · exact (psi.inj he).2.1.le
    exact ((psi_lt_psi_z_iff.mp he).resolve_left (lt_irrefl _)).2.le
  have hh := upper_cof ho hc hn hu (Bool.eq_false_iff.mpr hs)
  change _ ≤ fs (psi wT X z) _
  rw [(omega_psi _ hh _).2]
  apply upper_mono.monotone
  unfold X at hh
  cases w with
  | psi => rw [fs];exact node_ge hj
  | z =>
    by_cases he : u = z
    · subst u;rw [← node,leaf_cof] at hh;contradiction
    rw [fs,if_neg he]
    split
    · rw [count_natT,mulT]
      exact node_ge hj
    split
    · split <;> exact node_ge hj
    exact node_ge hj

theorem omega_high (h : Over r y) (ho : isOT y = true) (hc : cof y = .omega) (hn : 2 ≤ n) :
    prior r < fs y (natT n) :=
  (omega_first h ho hc).trans_lt (Nested.increasing hc (show 1 < n from hn))

theorem diag_high (h : Over r y) (hd : DiagAt u t (idx k) (node r y)) (hu : u ≤ idx k)
    (hn : η ≠ z) (he : u = idx r → node r z < η) : prior r < fsD y η := by
  obtain ⟨hy,hns,_⟩ := Normal.diag_arg hd
  by_cases hh : idx r = u ∧ y = t
  · obtain ⟨rfl,rfl⟩ := hh
    rw [fsD_eq_fs hd.node.2]
    exact big_high h hd.node.2 hn (fun _ => he rfl)
  have hv := hd.arg_inv hy hh
  rcases h.shape with ⟨x,w,rfl,hw,hl⟩|⟨j,p,w,rfl,hl,hj⟩
  · change _ < fsD (app (upper x) w) _
    rw [fsD_app _ hw]
    change isSucc (app (upper x) w) = false at hns
    rw [isSucc_app _ hw] at hns
    exact tail_high hl (.inr (LB.fsD_ne_z_of hn hw hns))
  have hw := hv.arg_inv (by simp) (fun hh => (idx_lt k).not_ge (hh.1.trans_le hu))
  rw [upper,fsD_psi (by simp) hw.not_succ]
  apply upper_mono
  cases w with
  | psi l m n =>
    rw [fsD]
    rcases hj.eq_or_lt with rfl|hj
    · rcases (z_le p).eq_or_lt with rfl|hp
      · have hns := hw.not_succ
        change isSucc (psi l m n) = false at hns
        exact psi_lt_psi.mpr (.inr (.inr ⟨rfl,rfl,(z_le _).lt_of_ne
          (Ne.symm (LB.fsD_ne_z_of hn (by simp) hns))⟩))
      exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,hp⟩))
    exact psi_lt_psi.mpr (.inl (Strip.mono (Nat.succ_lt_succ hj)))
  | z =>
    obtain ⟨hp,hs,_⟩ := Normal.diag_arg (r := j) hw
    rw [fsD_psi hp hs]
    rcases hj.eq_or_lt with rfl|hj
    · exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(z_le _).lt_of_ne (LB.fsD_ne_z_of hn hp hs).symm⟩)
    exact psi_lt_psi_z_iff.mpr (.inl (Strip.mono (Nat.succ_lt_succ hj)))

#print axioms big_high
#print axioms omega_high
#print axioms diag_high
end Ytosk.Inverse.Ramp
