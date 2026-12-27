import Inverse.Principal

/-! # The contribution of a forest placed after the first (211) block -/
namespace Ytosk.Inverse.Continuity
open T Relation Forest Markers
variable {k : Nat} {x y s : T}

def q (x : T) := omega (add one (omega x))

theorem q_ot (hx : isOT x = true) : isOT (q x) = true :=
  isOT_omega (isOT_add isOT_one (isOT_omega hx))

theorem q_lt (hx : isOT x = true) (hy : isOT y = true) (hl : x < y) : q x < q y :=
  omega_lt_omega (isOT_add isOT_one (isOT_omega hx)) (isOT_add isOT_one (isOT_omega hy))
    (Ytosk.add_lt_add_left one (omega_lt_omega hx hy hl))

theorem q_pos (hx : isOT x = true) : one < q x := by
  rcases (z_le x).eq_or_lt with rfl|h
  · decide
  exact (by decide : one < q z).trans (q_lt rfl hx h)

theorem absorb {b : T} (hh : one < psi z b z) : add one (psi z b z) = psi z b z := by
  unfold one at *; rw [add_psi_psi,if_pos hh]

theorem omega_bound (hx : isOT x = true) (hl : x < top k) : omega x < top k := by
  obtain ⟨n,_,hn⟩ := Markers.cofinal hx hl 0
  have h := omega_lt_omega hx (seq_ot k (n+1)).1 hn
  have he : omega (seq k (n+1)) = seq k (n+1) := Markers.fixed k n 0
  rw [he] at h
  exact h.trans (seq_lt_top k n)

theorem q_bound (hx : isOT x = true) (hl : x < top k) : q x < top k := by
  obtain ⟨n,_,hn⟩ := Markers.cofinal hx hl 0
  have h := q_lt hx (seq_ot k (n+1)).1 hn
  have he : omega (seq k (n+1)) = seq k (n+1) := Markers.fixed k n 0
  have hd : add one (seq k (n+1)) = seq k (n+1) := absorb (seq_pos k (n+1))
  unfold q at h ⊢
  rw [he,hd,he] at h
  exact h.trans (seq_lt_top k n)

theorem countable (hl : x < top k) : x < Om one :=
  hl.trans (psi_lt_psi.mpr (.inl (by decide : z < one)))

theorem shape (hx : isOT x = true) (hl : x < top k) :
    ∃ b, q x = psi z b z := by
  apply Logarithm.omega_shape (isOT_add isOT_one (isOT_omega hx))
  apply countable (k := k)
  obtain ⟨n,_,hn⟩ := Markers.cofinal (isOT_omega hx) (omega_bound hx hl) 0
  have h := Ytosk.add_lt_add_left one hn
  have he : add one (seq k (n+1)) = seq k (n+1) := absorb (seq_pos k (n+1))
  rw [he] at h
  exact h.trans (seq_lt_top k n)

theorem limit (hx : isOT x = true) (hl : x < top k) : cof (q x) = .omega := by
  have hp := q_pos hx
  rcases cof_of_lt_Om1 _ (q_ot hx) (countable (q_bound hx hl))
      ((z_le _).trans_lt hp).ne' with h|h
  · obtain ⟨b,he⟩ := shape hx hl
    have hs := (cof_props _).2 h
    rw [he,isSucc,last,beq_iff_eq] at hs
    exact (hp.ne' (he.trans hs)).elim
  exact h

theorem threshold (hx : isOT x = true) (hl : x < top k) (hn : z < x)
    (hy : isOT y = true) (h : y < omega x) :
    ∃ u, isOT u = true ∧ u < x ∧ ∀ v, isOT v = true → v < top k → u < v → y < omega v := by
  cases y with
  | z =>
    refine ⟨z,rfl,hn,fun v hv hv' _ => ?_⟩
    obtain ⟨b,he⟩ := Logarithm.omega_shape hv (countable hv')
    rw [he]; exact z_lt_psi _ _ _
  | psi a b c =>
    have ha := (h.trans (countable (omega_bound hx hl)))
    have he : a = z := lt_one_iff.mp ((lt_om_iff.mp ha).resolve_left (by simp))
    subst a
    obtain ⟨ho,_,hu⟩ := Logarithm.inverse (isOT_head hy)
    refine ⟨_,ho,(Logarithm.omega_reflect ho hx).mp ?_,fun v hv hv' huv => ?_⟩
    · rw [hu]; exact (head_le_self _).trans_lt h
    obtain ⟨b',he'⟩ := Logarithm.omega_shape hv (countable hv')
    have hh := omega_lt_omega ho hv huv
    rw [hu,he'] at hh
    rw [he']; exact lt_of_head_lt hh

theorem q_cofinal (hx : isOT x = true) (hl : x < top k) (hn : z < x)
    (hy : isOT y = true) (h : y < q x) :
    ∃ u, isOT u = true ∧ u < x ∧ ∀ v, isOT v = true → v < x → u < v → y < q v := by
  have he (v : T) (hv : isOT v = true) (hv' : v < top k) (hp : z < v) :
      q v = omega (omega v) := by
    have hh : one < omega v := omega_lt_omega (x := z) rfl hv hp
    obtain ⟨b,hb⟩ := Logarithm.omega_shape hv (countable hv')
    rw [hb] at hh
    rw [q,hb,absorb hh]
  rw [he x hx hl hn] at h
  obtain ⟨w,hw,hw',hw''⟩ := threshold (isOT_omega hx) (omega_bound hx hl)
    ((z_le one).trans_lt (show one < omega x from omega_lt_omega (x := z) rfl hx hn)) hy h
  obtain ⟨u,hu,hu',hu''⟩ := threshold hx hl hn hw hw'
  refine ⟨u,hu,hu',fun v hv hv' huv => ?_⟩
  rw [he _ hv (hv'.trans hl) ((z_le _).trans_lt huv)]
  exact hw'' _ (isOT_omega hv) (omega_bound hv (hv'.trans hl)) (hu'' v hv (hv'.trans hl) huv)

structure Seed (k : Nat) (x : T) : Prop where
  single : Single x
  pos : one < x
  outer : isOT (F k x) = true

theorem seed (ho : isOT x = true) (hp : one < x) (hl : x < top k)
    (hh : ∃ b, x = psi z b z) : Seed k x := by
  have hg := Fixed.growth ho hp hl
  obtain ⟨b,rfl⟩ := hh
  refine ⟨⟨ho,_,_,rfl⟩,hp,?_⟩
  have hb : b < tw (psi z b z) (k+1) := by
    rcases psi_lt_psi.mp hg with h|⟨_,h⟩|⟨_,_,h⟩
    · exact (lt_irrefl' _ h).elim
    · exact h
    · exact (lt_irrefl' _ h).elim
  refine isOT_psi_iff.mpr ⟨rfl,tw_ot ho _,rfl,z_le _,
    tw_comps _ (z_lt_psi _ _ _) ?_⟩
  intro g hg
  simp [comps,lt_z_false] at hg
  rcases hg with rfl|hg
  · exact hb
  exact (comps_lt ho _ hg).trans hb

theorem q_seed (hx : isOT x = true) (hl : x < top k) : Seed k (q x) :=
  seed (q_ot hx) (q_pos hx) (q_bound hx hl) (shape hx hl)

#print axioms q_cofinal
#print axioms q_seed
end Ytosk.Inverse.Continuity
