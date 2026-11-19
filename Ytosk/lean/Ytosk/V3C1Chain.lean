import Ytosk.V3C1Lit

/- The counted-only chain conjecture was withdrawn. These two local facts
are independent of the top theorem and of that conjecture. -/
namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

/-- Every argument component survives a normalization step at a visible index. -/
theorem comps_step_of_arg {a b s y u g : T} (hot : isOT (psi s y z) = true)
    (hs : ¬ s < u) (hg : g ∈ comps u y) : g ∈ comps u (step a b s y z) := by
  unfold step
  split
  · rw [H_eq hot, comps_app]
    have hparts : g ∈ comps u (split y (psi (succ s) z z)).1 ∨
        g ∈ comps u (split y (psi (succ s) z z)).2 := by
      have he := split_app (psi (succ s) z z) y
      rw [← he, comps_app] at hg
      exact List.mem_append.mp hg
    rcases hparts with hhi | hlo
    · exact List.mem_append_left _ hhi
    · have hne : (split y (psi (succ s) z z)).2 ≠ z := by
        intro he
        rw [he] at hlo
        simp [comps] at hlo
      rw [if_neg hne]
      exact List.mem_append_right _ (comps_psi_mem_of hs (Or.inr (Or.inl hg)))
  · exact c1_comps_add_right u (comps_psi_mem_of hs (Or.inr (Or.inl hg))) b

/-- C1 makes q an upgrade target of its immediate predecessor, independently of c0. -/
theorem c1_upg_qm1 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q]) :
    upg M (q - 1) = some q := by
  have hx : r + L + 1 = M.length := hlen
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  obtain ⟨hpq, hnqT, hxb⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hqM : q ∈ children M r := mem_children_iff.mpr ⟨by omega, hpq⟩
  -- the upgrader of `q` is `q − 1`
  have hxq : r + L ∈ children M q := mem_children_iff.mpr ⟨by omega, hq⟩
  have he1q : entry M 1 q ≠ 0 := by
    have h1 := par1_entry_lt (par1_x_r (by omega) I.z2 I.z1 hr)
    have heq : entry M 1 (r + L) = entry M 1 q :=
      e1_of_col (show col M (r + L) = (entry M 0 q + 1, entry M 1 q, 1) from hxb)
    omega
  have he2q : entry M 2 q ≠ 0 := by have := I.be q (r + L) hxq hxb; omega
  have hchg : ChgX M (r + L) false q := ChgX.snb he1q he2q hxq hxb
  have hTop := (chg_struct hx I.r0p I.z2 I.sd I.z1 I.uat I.uab hchg).1 rfl hqx
  have hqb' : col M q ≠ bump M r := fun h => by
    have := I.be r q hqM h; have := (par2_facts I.z2 (by omega) hr).1; omega
  have hnq : ¬ Counted M r q := by
    intro hc
    apply hnqT
    refine ⟨by rw [col_take M hqx, bump_take M (by omega)]; exact hc.1, fun ⟨hU, _⟩ => ?_⟩
    apply hc.2
    refine ⟨?_, ?_⟩
    · obtain ⟨k, hk1, hk⟩ := (isUpg_take M (by omega) q).mp hU
      unfold isUpg; rw [List.any_eq_true]
      exact ⟨k, List.mem_range.mpr (by omega), by simp [hk]⟩
    · have hchq := children_split_x hx hxq
      unfold topped; rw [hchq, List.getLast?_append]; simp [hxb]
  have hUq : isUpg M q = true := by
    by_contra h
    exact hnq ⟨hqb', fun h' => h h'.1⟩
  unfold isUpg at hUq
  rw [List.any_eq_true] at hUq
  obtain ⟨i, _, hiq⟩ := hUq
  have hui : upg M i = some q := by simpa using hiq
  obtain ⟨m, _, _, _, hcase⟩ := upg_spec hui
  have hqi : q = i + 1 := by
    rcases hcase with h | ⟨hA, hlt⟩
    · exact h
    · exact absurd (no_anc_upg hx I.r0p I.z2 I.sd I.z1 I.uat I.uab hTop hqx hui hA hlt) id
  have hupq : upg M (q - 1) = some q := by rw [show q - 1 = i by omega]; exact hui
  exact hupq

end Ytosk.ACpF

#print axioms Ytosk.ACpF.comps_step_of_arg
#print axioms Ytosk.ACpF.c1_upg_qm1
