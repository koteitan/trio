import Inverse.VaultReturnStrictBump

/-! # Strict growth along the rightmost path, adapted from Ytosk.V3RootPath -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace StrictTake
variable (ctx : Data M x) (hG : Good3 M (valuation M))
include ctx hG

theorem of_sub {i} (hi : i < x) (h : (valuation (M.take x)).v i < (valuation M).v i) :
    (valuation (M.take x)).o i < (valuation M).o i := by
  have st := Sibling.take (i:=x) ctx.std
  rw [o_cl_eq (consistent st.1 st.2) ctx.pre (by rw [lenT ctx.len];exact hi),
    o_cl_eq (consistent ctx.std.1 ctx.std.2) hG (by have := ctx.len;omega : i < M.length)]
  exact psi_lt_psi_z_iff.mpr (.inl h)

theorem lost_upgrade (hu : upg M (x - 1) = some x) : (valuation (M.take x)).v (x - 1) < (valuation M).v (x - 1) := by
  have hx := ctx.len
  have st := Sibling.take (i:=x) ctx.std
  obtain ⟨rk,hrk⟩ := rk_std st.1 st.2
  have hx1 : 0 < x := by have := upg_succ_lt hu; omega
  have hiM : x - 1 < M.length := by omega
  have hxM : x < M.length := by omega
  obtain ⟨he1, he2'⟩ := upg_e12 hu
  have he2 : entry M 2 (x - 1) = 0 := by have := ctx.inv.z2 (x - 1); omega
  obtain ⟨m, hm1, hm2, hcol, _⟩ := upg_spec hu
  have hVot : isOT (vOpt (valuation M) (par M 1 (x - 1))) = true := by
    rw [hm1]; exact hG.ot_v m (by have := par_lt M 1 (x - 1) m hm1; omega)
  have hxc : children M x = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro c hc; have := mem_children hc; omega
  have ev : (valuation M).v (x - 1) = (valuation M).v x :=
    v_upg_eq (consistent ctx.std.1 ctx.std.2) hiM he1 he2 hu hVot (fun _ hj _ _ _ => by rw [hxc] at hj; simp at hj)
  have hx1e : entry M 1 x ≠ 0 := by
    have : entry M 1 x = (col M x).2.1 := rfl
    rw [this, hcol]; exact he1
  have hx2e : entry M 2 x ≠ 0 := by have := upg_target_e2 hu; omega
  have evx : (valuation M).v x = add (vOpt (valuation M) (par M 1 (x - 1))) (psi z one z) := by
    rw [((consistent ctx.std.1 ctx.std.2) x hxM).2]; unfold vRhs
    rw [if_neg hx1e, if_neg hx2e, hxc, hm2, ← hm1]
    simp only [List.map_nil]
    rw [sumN_singleton (t := one) ⟨rfl, z, z, rfl⟩, omega_small one_lt_E0]
    exact sf_ot (isOT_add hVot rfl)
  have ev' := v_last_take (x := x) hx ctx.inv.r0p ctx.inv.z2 ctx.inv.sibDec ctx.inv.z1c ctx.inv.uat ctx.inv.uab (consistent ctx.std.1 ctx.std.2) hG (consistent st.1 st.2) hrk (r := x - 1) (by omega) he1 he2
  rw [sf_ot (isOT_add hVot isOT_one)] at ev'
  rw [ev', ev, evx]
  exact add_lt_add_left _ (psi_lt_psi_z_iff.mpr (Or.inr ⟨rfl, T.z_lt_psi _ _ _⟩))

theorem path (hR12 : R12 M) (hBE : BumpE2 M) (n : Nat) : ∀ a d, d - a ≤ n → d ≤ x → Anc0 M a d →
    (d < x → ∀ p, ((∃ t, par M 0 p = some t ∧ col M p = bump M t) ∨ isUpg M p = true) → p ≠ d) →
    (d < x → (valuation (M.take x)).o d < (valuation M).o d) →
    (∀ t, a < t → Anc0 M t d → ¬ Anc0 M t (d + 1)) →
    (∀ e ∈ children M a, d < e → ¬ Counted M a e ∧ col M e ≠ bump M a) →
    a < x → (valuation (M.take x)).o a < (valuation M).o a := by
  have hx := ctx.len
  have st := Sibling.take (i:=x) ctx.std
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro a d hn hdx had hd2 hD hend htr
  have hdl : d < M.length := by omega
  have key : ∀ m t, d - t ≤ m → Anc0 M a t → Anc0 M t d → t < x → (valuation (M.take x)).o t < (valuation M).o t := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
    intro t hm hat htd htx
    by_cases htd' : t = d
    · subst htd'; exact hD htx
    obtain ⟨p, hpt, hpd⟩ := anc0_child htd htd'
    have htp := par_lt M 0 p t hpt
    have hpdl := hpd.le
    have hpl : p < M.length := by omega
    have hpM : p ∈ children M t := mem_children_iff.mpr ⟨hpl, hpt⟩
    have hat' := hat.le
    have hap : Anc0 M a p := Anc0.trans hat (Anc0.step hpt (Anc0.refl t))
    have ihp : ∀ q, Anc0 M a q → Anc0 M q d → p ≤ q → q < x → (valuation (M.take x)).o q < (valuation M).o q :=
      fun q haq hqd hpq hqx => ihm (d - q) (by omega) q (Nat.le_refl _) haq hqd hqx
    -- the children of `t` after `p` are neither counted nor bump children
    have hT : ∀ e ∈ children M t, p < e → ¬ Counted M t e ∧ col M e ≠ bump M t := by
      intro e he hpe
      have hde := sib_after_gt hpt hpd he hpe
      rcases Nat.eq_or_lt_of_le hat' with heq | hlt
      · subst heq; exact htr e he hde
      · exfalso
        have hAe : Anc0 M t e := Anc0.step (mem_children_iff.mp he).2 (Anc0.refl t)
        exact hend t hlt htd (anc_between hAe (d + 1) (by omega) (by omega))
    obtain ⟨L, R, hLR⟩ := List.append_of_mem hpM
    obtain ⟨hLp, hRp⟩ := sib_order (children_sorted M t) hLR
    have hchT : children M t = L ++ [p] ++ R := by rw [hLR]; simp
    have hLx : ∀ d' ∈ L, ∀ e ∈ children M d', e < x := fun d' hd' e he => by
      have hd'M : d' ∈ children M t := by rw [hLR]; simp [hd']
      have := sib_before_lt hpt hd'M (hLp d' hd') he
      omega
    by_cases hc : Counted M t p
    · -- a counted edge: `p` is the last counted child
      have hpCL : p ∈ CL M t := by unfold CL; exact List.mem_filter.mpr ⟨hpM, by simpa using hc⟩
      refine strict_frame ctx hG htx hpCL (fun e he => ?_)
        (fun hpx => ihp p hap hpd (le_refl _) hpx)
      have heM : e ∈ children M t := (List.mem_filter.mp he).1
      have hec : Counted M t e := by simpa using (List.mem_filter.mp he).2
      by_contra hlt
      exact (hT e heM (by omega)).1 hec
    by_cases hb : col M p = bump M t
    · -- a bump edge
      have hp2 : entry M 2 p = 1 := e2_of_col (show col M p = (entry M 0 t + 1, entry M 1 t, 1) from hb)
      have he1 : entry M 1 t ≠ 0 := by
        have h1 : entry M 1 p = entry M 1 t :=
          e1_of_col (show col M p = (entry M 0 t + 1, entry M 1 t, 1) from hb)
        intro h0
        rw [← h1] at h0
        have := hR12 p h0
        omega
      have he2 : entry M 2 t ≠ 0 := by rw [hBE t p hpM hb]; omega
      apply of_sub ctx hG htx
      by_cases hpd' : p = d
      · -- `p = x` is the bump child
        have hdx' : d = x := by
          rcases Nat.lt_or_ge d x with h | h
          · exact absurd hpd' (hd2 h p (Or.inl ⟨t, hpt, hb⟩))
          · omega
        subst hpd'
        rw [hdx'] at hpM hb
        exact bump_end ctx hG htx he1 he2
          (children_split_x hx hpM) hb
      obtain ⟨p', hpp', hp'd⟩ := anc0_child hpd hpd'
      have hp'dl := hp'd.le
      have hpp'lt := par_lt M 0 p' p hpp'
      obtain ⟨K, hK⟩ := List.getLast?_eq_some_iff.mp (last_child_path hdl hpp' hp'd (hend p (by omega) hpd))
      exact bump_inner ctx hG htx he1 he2 hchT hb
        (fun e he => (hT e (by rw [hLR] at hpM ⊢; simp [he]) (hRp e he)).2) hK hLx
        (fun hp'x => ihp p' (Anc0.trans hap (Anc0.step hpp' (Anc0.refl p))) hp'd (by omega) hp'x)
    -- an upgraded, topped child: around through `p − 1`
    obtain ⟨hiu, htop⟩ := (not_counted_iff hc).resolve_left hb
    have hiu0 := hiu
    unfold isUpg at hiu
    rw [List.any_eq_true] at hiu
    obtain ⟨k0, _, hk0⟩ := hiu
    have hu : upg M k0 = some p := of_decide_eq_true hk0
    have hk0p : k0 = p - 1 := by
      obtain ⟨_, _, _, _, hcase⟩ := upg_spec hu
      rcases hcase with h | ⟨hA, hlt⟩
      · omega
      · exfalso
        have := ctx.inv.uat k0 p hu (by have := hA.le; omega)
        rw [this] at htop; cases htop
    rw [hk0p] at hu
    have hp0 : 0 < p := by omega
    obtain ⟨he1u, he2u⟩ := upg_e12 hu
    have he2z : entry M 2 (p - 1) = 0 := by have := ctx.inv.z2 (p - 1); omega
    -- `o′(p − 1) < o(p − 1)`
    have hs1 : (valuation (M.take x)).o (p - 1) < (valuation M).o (p - 1) := by
      by_cases hpd' : p = d
      · have hdx' : d = x := by
          rcases Nat.lt_or_ge d x with h | h
          · exact absurd hpd' (hd2 h p (Or.inr hiu0))
          · omega
        subst hpd'
        rw [hdx'] at hu ⊢
        exact of_sub ctx hG (by omega)
          (lost_upgrade ctx hG hu)
      have hpx : p < x := by omega
      obtain ⟨m0, hm1, hm2, hcol, _⟩ := upg_spec hu
      have hp2 : entry M 2 p ≠ 0 := by have := upg_target_e2 hu; omega
      have hp1 : entry M 1 p ≠ 0 := by
        have : entry M 1 p = (col M p).2.1 := rfl
        rw [this, hcol]; exact he1u
      obtain ⟨p', hpp', hp'd⟩ := anc0_child hpd hpd'
      have hp'dl := hp'd.le
      have hpp'lt := par_lt M 0 p' p hpp'
      have hlast := last_child_path hdl hpp' hp'd (hend p (by omega) hpd)
      have htop' := htop
      unfold topped at htop'
      rw [hlast] at htop'
      have hb' : col M p' = bump M p := by simpa using htop'
      obtain ⟨K', hK'⟩ := List.getLast?_eq_some_iff.mp hlast
      have hK'x : ∀ d' ∈ K', ∀ e ∈ children M d', e < x := fun d' hd' e he => by
        have hd'M : d' ∈ children M p := by rw [hK']; simp [hd']
        have hd'p' : d' < p' := (sib_order (children_sorted M p) (R := []) (by rw [hK'])).1 d' hd'
        have := sib_before_lt hpp' hd'M hd'p' he
        omega
      have hvp : (valuation (M.take x)).v p < (valuation M).v p := by
        by_cases hp'd' : p' = d
        · have hdx' : d = x := by
            rcases Nat.lt_or_ge d x with h | h
            · exact absurd hp'd' (hd2 h p' (Or.inl ⟨p, hpp', hb'⟩))
            · omega
          rw [hp'd', hdx'] at hK' hb'
          exact bump_end ctx hG hpx hp1 hp2 hK' hb'
        obtain ⟨p'', hpp'', hp''d⟩ := anc0_child hp'd hp'd'
        have hp''dl := hp''d.le
        have hpp''lt := par_lt M 0 p'' p' hpp''
        obtain ⟨K, hK⟩ := List.getLast?_eq_some_iff.mp
          (last_child_path hdl hpp'' hp''d (hend p' (by omega) hp'd))
        exact bump_inner ctx hG hpx hp1 hp2 (R:=[]) (by simpa using hK') hb' (by simp) hK hK'x
          (fun hp''x => ihp p'' (Anc0.trans hap (Anc0.step hpp'' (Anc0.step hpp' (Anc0.refl p))))
            hp''d (by omega) hp''x)
      -- `v(p − 1) = v(p)` in `M` and in `M.take x`
      have hiM : p - 1 < M.length := by omega
      have hiT : p - 1 < (M.take x).length := by rw [List.length_take]; omega
      have hmi := par_lt M 1 (p - 1) m0 hm1
      have hVot : isOT (vOpt (valuation M) (par M 1 (p - 1))) = true := by rw [hm1]; exact hG.ot_v m0 (by omega)
      have ek : (valuation M).v (p - 1) = (valuation M).v p :=
        v_upg_eq (consistent ctx.std.1 ctx.std.2) hiM he1u he2z hu hVot (fun _ _ _ k' hk' => hG.ot_o k' (mem_children hk').2)
      have huT : upg (M.take x) (p - 1) = some p := by rw [upg_take M (by omega)]; exact hu
      have ek' : (valuation (M.take x)).v (p - 1) = (valuation (M.take x)).v p := v_upg_eq (consistent st.1 st.2) hiT (by rw [entry_take M 1 (by omega)]; exact he1u)
        (by rw [entry_take M 2 (by omega)]; exact he2z) huT
        (by rw [par_take M 1 (p - 1) (by omega), hm1]; exact (ctx.pre.ot_v m0 (by rw [lenT hx]; omega)))
        (fun _ _ _ k' hk' => (ctx.pre.ot_o k' (by rw [lenT hx]; have := (mem_children hk').2; rw [List.length_take] at this; omega)))
      apply of_sub ctx hG (by omega)
      rw [ek, ek']; exact hvp
    by_cases ht1 : t = p - 1
    · rw [ht1]; exact hs1
    have hpd2 : p ≤ d := hpdl
    have hAt : Anc0 M t (p - 1) :=
      anc_between (Anc0.step hpt (Anc0.refl t)) (p - 1) (by omega) (by omega)
    refine ihn ((p - 1) - t) (by omega) t (p - 1) (Nat.le_refl _) (by omega) hAt
      (fun _ => ne_of_e2z he2z) (fun _ => hs1) ?_ ?_ htx
    · intro u htu hup hup'
      rw [show p - 1 + 1 = p by omega] at hup'
      by_cases hup2 : u = p
      · have := hup.le; omega
      · have := (anc0_par hup' hup2 hpt).le; omega
    · intro e he hpe
      rcases Nat.eq_or_lt_of_le (show p ≤ e by omega) with heq | hlt
      · subst heq; exact ⟨hc, hb⟩
      · exact hT e he hlt
  exact key (d - a) a (Nat.le_refl _) (Anc0.refl a) had

theorem active (path' : Anc0 M i x) (hi : i < x) :
    (valuation (M.take x)).o i < (valuation M).o i := by
  have := ctx.len
  exact path ctx hG ctx.inv.r12 ctx.inv.bumpE2 (x-i) i x le_rfl le_rfl path'
    (by intro h;omega) (by intro h;omega)
    (fun t _ htx => not_anc_out (by omega) (by have := htx.le;omega))
    (by intro e he;have := (mem_children he).2;omega) hi

end StrictTake

#print axioms StrictTake.active
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
