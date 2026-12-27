import Inverse.RampBarrier

/-! # Transporting the bound past a common initial sum -/
namespace Ytosk.Inverse.Ramp
open T Levels Forest
variable {a u b x y v t μ η P : T} {r n k : Nat}

structure Across (r : Nat) (b y : T) : Prop where
  lt : b < y
  ot : isOT (psi z b z) = true
  eq : ∃ P t, b = app P (prior r) ∧ y = app P t ∧ Over r t

theorem Across.lower (h : Across r b y) (hv : b < v) (hl : v < y) : Across r b v := by
  refine ⟨hv,h.ot,?_⟩
  obtain ⟨p,t,rfl,rfl,_,j,hj⟩ := h.eq
  obtain ⟨q,hq,hh,hq'⟩ := between_app hv hl.le
  exact ⟨p,q,rfl,hq,hh,j,hq'.trans hj⟩

theorem suffix_diag (hn : v ≠ z) (hd : DiagAt u t μ (app P v)) : DiagAt u t μ v := by
  induction P with
  | z => exact hd
  | psi a b c _ _ ih =>
    have he : app c v ≠ z := fun he => hn (app_eq_z he).2
    apply ih
    rw [app_psi] at hd
    generalize app c v = q at hd he ⊢
    cases q with
    | z => contradiction
    | psi => cases hd with | rest h => exact h

theorem Across.big (h : Across r b y) (hc : cof y = .big μ) (hn : η ≠ z)
    (hp : idx r ≤ μ → node r z < η) : b < fs y η := by
  obtain ⟨p,v,rfl,rfl,hv⟩ := h.eq
  have hy := ((z_le _).trans_lt hv.1).ne'
  rw [cof_app _ hy] at hc
  rw [fs_app _ hy,app_lt_app_left_iff]
  exact big_high hv hc hn hp

theorem Across.omega (h : Across r b y) (ho : isOT y = true) (hc : cof y = .omega)
    (hn : 2 ≤ n) : b < fs y (natT n) := by
  obtain ⟨p,v,rfl,rfl,hv⟩ := h.eq
  have hy := ((z_le _).trans_lt hv.1).ne'
  rw [cof_app _ hy] at hc
  rw [fs_app _ hy,app_lt_app_left_iff]
  exact omega_high hv (isOT_app_right ho) hc hn

theorem Across.diag (h : Across r b y) (hd : DiagAt u t (idx k) (node r y)) (hu : u ≤ idx k)
    (hn : η ≠ z) (he : u = idx r → node r z < η) : b < fsD y η := by
  obtain ⟨p,v,rfl,rfl,hv⟩ := h.eq
  have hy := ((z_le _).trans_lt hv.1).ne'
  obtain ⟨hy',hs,_⟩ := Normal.diag_arg hd
  by_cases hh : idx r = u ∧ app p v = t
  · obtain ⟨rfl,rfl⟩ := hh
    rw [fsD_eq_fs hd.node.2]
    exact h.big hd.node.2 hn (fun _ => he rfl)
  have hq := suffix_diag hy (hd.arg_inv hy' hh)
  rw [isSucc_app _ hy] at hs
  rw [fsD_app _ hy,app_lt_app_left_iff]
  exact diag_high hv (.arg hy hs hq) hu hn he

#print axioms Across.diag
end Ytosk.Inverse.Ramp

