import Ytosk.V3TopC1LU

/- The counted-only chain conjecture was withdrawn. These local facts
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
theorem c1_upg_pred {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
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

/-- The final counted child supplies the final normalization step for any column. -/
theorem c1_arg_last_step {T0 : Mat} {τ : Valn} (hC : Cons T0 τ) (hG : Good3 T0 τ)
    {a b : Nat} {pre : List Nat} (hCL : CL T0 a = pre ++ [b]) :
    argT T0 τ a = step (τ.v a) (spArg (τ.v a) z (sumN (pre.map τ.o)))
      (τ.v b) (argT T0 τ b) z := by
  have hb : b ∈ CL T0 a := by rw [hCL]; simp
  have hbT := (mem_children (cl_mem_children hb)).2
  have haT : a < T0.length := by have := (mem_children (cl_mem_children hb)).1; omega
  have hob : τ.o b = psi (τ.v b) (argT T0 τ b) z := o_cl_eq hC hG hbT
  obtain ⟨hs, hp⟩ := cl_vals hC hG haT
  have hmap : (CL T0 a).map τ.o = pre.map τ.o ++ [psi (τ.v b) (argT T0 τ b) z] := by
    rw [hCL, List.map_append]
    simp only [List.map_cons, List.map_nil, hob]
  rw [hmap] at hs hp
  unfold argT
  rw [hmap, spArg_snoc hs hp]
  rfl

/-- Every column on the path from c0 to q-1 has its value above all levels u <= V. -/
theorem c1_path_v_bound {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    {τ : Valn} (hτ : Cons (M.take (r + L)) τ) {Lc : List Nat} {c0 a : Nat}
    (hCL : CL (M.take (r + L)) r = Lc ++ [c0])
    (hca : Anc0 (M.take (r + L)) c0 a) (hak : Anc0 (M.take (r + L)) a (q - 1))
    {u : T} (hu : ¬ lt (ρ.v r) u = true) : ¬ τ.v a < u := by
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hkx : q - 1 < r + L := by omega
  have hTlen : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hkT : q - 1 < (M.take (r + L)).length := by rw [hTlen]; exact hkx
  have hrT : r < (M.take (r + L)).length := by rw [hTlen]; exact hrx
  have haT : a < (M.take (r + L)).length := Nat.lt_of_le_of_lt hak.le hkT
  have hcCL : c0 ∈ CL (M.take (r + L)) r := by rw [hCL]; simp
  have hrc : Anc0 (M.take (r + L)) r c0 := anc0_of_child (cl_mem_children hcCL)
  have hra : Anc0 (M.take (r + L)) r a := hrc.trans hca
  have hrk : Anc0 (M.take (r + L)) r (q - 1) := hra.trans hak
  obtain ⟨hpq, _, _⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hqM : q ∈ children M r := mem_children_iff.mpr ⟨by omega, hpq⟩
  have hup := c1_upg_pred hM hS I hlen hr hq hqr hncl
  obtain ⟨m, hp1k, hp1q, hcol, _⟩ := upg_spec hup
  have hmr : m = r := by
    apply anc0_eq_of_e0 (anc0_of_par M 1 m q hp1q) (anc0_of_child hqM)
    have h0 := congrArg Prod.fst hcol
    have h0r := I.r0p q r hpq
    change entry M 0 q = entry M 0 m + 1 at h0
    omega
  subst m
  have hp1T : par (M.take (r + L)) 1 (q - 1) = some r := by
    rw [par_take M 1 (q - 1) hkx]
    exact hp1k
  have hguardK : TRIO.le1 (M.take (r + L)) r (q - 1) :=
    le1_par1_up ⟨hrT, hrT, Relation.ReflTransGen.refl⟩ hp1T hkT
  have hguardA : TRIO.le1 (M.take (r + L)) r a := by
    apply (le1_window haT hra).mpr
    intro b hrb hba hbr
    exact (le1_window hkT hrk).mp hguardK b hrb (hba.trans hak) hbr
  have hx1 : M.length - 1 = r + L := by omega
  have hτ' : Cons (M.take (M.length - 1)) τ := by rw [hx1]; exact hτ
  have hG := good3_take_anyV3U I (Ctx.drop (by omega)) (by omega) hτ'
  rw [hx1] at hG
  have hvr : τ.v r = ρ.v r :=
    v_take_of_untopped I hlen hrx (topP_C hM hS I hlen hr hq hqr) hτ
  have hle : ρ.v r ≤ τ.v a := by
    rw [← hvr]
    exact v_le_of_le1 (vMono1_of hτ hG) (a + 1) r a (Nat.lt_succ_self _) hguardA
  exact not_lt.mpr (le_trans (not_lt.mp hu) hle)

end Ytosk.ACpF

#print axioms Ytosk.ACpF.comps_step_of_arg
#print axioms Ytosk.ACpF.c1_upg_pred

#print axioms Ytosk.ACpF.c1_arg_last_step
#print axioms Ytosk.ACpF.c1_path_v_bound
