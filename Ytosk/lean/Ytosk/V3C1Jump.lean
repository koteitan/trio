/-
**`C1LitU` along the jump path (2026-12-11).**

The leaf `C1UntopLinks` is false (`V3C1LinksCex.lean`): a link of the row-0 path from an untopped `c0` to `q - 1`
can go to an upgrade target that is topped, which is not counted. This file proves `C1LitU` without that leaf.
Every child `d` of `e` is a bump child, a counted child, or an upgrade target that is topped (`Counted`). In the
last case `upg(d - 1) = d` (`UAT`), `v(d - 1) = v(d)` (`v_upg_takeG`), and `d - 1` is the last column of the
subtree of the previous sibling of `d`: the components of `qnS` are carried from `d` to `d - 1` and up through the
previous sibling. A topped child has argument `0`, so it is kept by the step of its parent (`keep_topped`).
-/
import Ytosk.V3C2NoMid

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

/-- The argument of a topped column of a prefix is `0`. -/
theorem argT_topped {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (I : Inv3W M ρ rk) {k : Nat}
    (hk : k ≤ M.length) {τ : Valn} {a : Nat} (hak : a < k) (hatop : topped (M.take k) a = true) :
    argT (M.take k) τ a = z := by
  have hNo := cl_nil_of_topped I.r0p I.z2 I.sd I.z1 I.be hk hak hatop
  simp [argT, hNo, spArg, sumN]

/-- **A topped last counted child is kept by the step of its parent**: its argument is `0`, so the step does
not trigger. -/
theorem keep_topped {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (I : Inv3W M ρ rk) {k : Nat}
    (hk : k ≤ M.length) {τ : Valn} (hτ : Cons (M.take k) τ) (hG : Good3 (M.take k) τ)
    {p a : Nat} {pre : List Nat} (hpre : CL (M.take k) p = pre ++ [a]) (hak : a < k)
    (hatop : topped (M.take k) a = true) :
    τ.o a ∈ summands (argT (M.take k) τ p) := by
  have hTlen : (M.take k).length = k := by rw [List.length_take]; omega
  have haT : a < (M.take k).length := by rw [hTlen]; exact hak
  have hNo := cl_nil_of_topped I.r0p I.z2 I.sd I.z1 I.be hk hak hatop
  have harg0 : argT (M.take k) τ a = z := argT_topped I hk hak hatop
  have hoa : τ.o a = psi (τ.v a) z z := by
    rw [o_cl_eq hτ hG haT, hNo]
    rfl
  rw [c1_arg_last_step hτ hG hpre, harg0, step, if_neg (fun h => T.not_lt_z _ h.1)]
  obtain ⟨P, hacc, _⟩ := add_eq_app_prefix (spArg (τ.v p) z (sumN (pre.map τ.o))) (psi (τ.v a) z z)
  rw [hacc, summands_app, hoa]
  simp [summands]

/-- A topped upgrade target is upgraded from the previous column (`UAT`). -/
theorem upg_prev_of_topped {N : Mat} (hU : UAT N) {d : Nat} (hiu : isUpg N d = true)
    (htop : topped N d = true) : 1 ≤ d ∧ upg N (d - 1) = some d := by
  unfold isUpg at hiu
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hiu
  have hj' : upg N j = some d := by simpa using hj
  by_cases hjd : d = j + 1
  · subst hjd
    exact ⟨by omega, by simpa using hj'⟩
  · exact absurd htop (by rw [hU j d hj' hjd]; simp)

/-- The column before an upgrade target `d` that is a child of `e` is not `e`. -/
theorem upg_src_ne_par {N : Mat} (hR0 : R0P N) {e d : Nat} (hd : d ∈ children N e)
    (hu : upg N (d - 1) = some d) : e < d - 1 := by
  have hed := (mem_children hd).1
  obtain ⟨m, hm1, _, hcol, _⟩ := upg_spec hu
  by_contra hne
  have he : d - 1 = e := by omega
  rw [he] at hm1
  have hme := par_lt N 1 e m hm1
  have hAm : Anc0 N m e := anc0_of_par N 1 m e hm1
  have hlt := anc0_e0_lt hAm (by omega)
  have h0 := congrArg Prod.fst hcol
  change entry N 0 d = entry N 0 m + 1 at h0
  have hpd : par N 0 d = some e := (mem_children_iff.mp hd).2
  have h0e := hR0 d e hpd
  omega

/-- The previous sibling of an upgrade target: the child `b` of `e` above `d - 1` ends at `d - 1`, `d - 1` has no
children, and no child of `e` lies strictly between `b` and `d`. -/
theorem jump_sib {N : Mat} (hR0 : R0P N) {e d : Nat} (hd : d ∈ children N e)
    (hu : upg N (d - 1) = some d) :
    ∃ b ∈ children N e, EndAt N b (d - 1) ∧ children N (d - 1) = [] ∧
      ∀ c ∈ children N e, b < c → d ≤ c := by
  have hed := upg_src_ne_par hR0 hd hu
  have hdN := (mem_children hd).2
  have hAed : Anc0 N e d := anc0_of_child hd
  have hAe : Anc0 N e (d - 1) := anc_between hAed (d - 1) (by omega) (by omega)
  obtain ⟨b, hb, hbk⟩ := child_toward hAe (by omega) (by omega)
  have hbd : b < d := by have := hbk.le; omega
  have hbne : b ≠ d := by omega
  have hEnd : EndAt N b (d - 1) := by
    refine ⟨hbk.le, fun t hbt htk => anc_between hbk t hbt htk, ?_⟩
    rw [show d - 1 + 1 = d by omega]
    exact not_anc_sib hb hd hbne
  refine ⟨b, hb, hEnd, ?_, ?_⟩
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro c hc
    exact end_no_child (j := d) (by rwa [show d - 1 = d - 1 from rfl]) hbd hdN c hc
  · intro c hc hbc
    by_contra hcd
    have hck : c ≤ d - 1 := by omega
    exact not_anc_sib hb hc (by omega) (anc_between hbk c hbc.le hck)

/-- No upgrade target comes right after a bump child: if `b` is a bump child of `e` and the upgrade source `d - 1`
of a child `d` of `e` lies below `b`, then row 2 of `d` would be `2`. -/
theorem no_jump_after_bump {N : Mat} (hR0 : R0P N) (hZ2 : Z2 N) (hBE : BumpE2 N) {e b d : Nat}
    (hb : b ∈ children N e) (hbb : col N b = bump N e) (hd : d ∈ children N e)
    (hu : upg N (d - 1) = some d) (hbd : Anc0 N b (d - 1)) : False := by
  obtain ⟨m, hm1, _, hcol, _⟩ := upg_spec hu
  have hAm : Anc0 N m (d - 1) := anc0_of_par N 1 m (d - 1) hm1
  have hAe : Anc0 N e (d - 1) := (anc0_of_child hb).trans hbd
  have h0 := congrArg Prod.fst hcol
  change entry N 0 d = entry N 0 m + 1 at h0
  have hpd : par N 0 d = some e := (mem_children_iff.mp hd).2
  have h0e := hR0 d e hpd
  have hme : m = e := anc0_eq_of_e0 hAm hAe (by omega)
  subst hme
  have h2 := congrArg (fun t : Nat × Nat × Nat => t.2.2) hcol
  change entry N 2 d = entry N 2 m + 1 at h2
  have he2 := hBE m b hb hbb
  have := hZ2 d
  omega

/-- `C1LitU` without the level premise (2026-12-11): the proof below does not use it. -/
def C1LitUA (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ →
    ∀ Lc c0, CL (M.take (r + L)) r = Lc ++ [c0] → topped (M.take (r + L)) c0 = false →
    ∀ u, ¬ lt (ρ.v r) u = true →
      ∀ g ∈ comps u (qnS M ρ r L q), g ∈ comps u (ρ.v r) ∨ g ∈ comps u (t2X1 M r L τ)

/-- **`C1LitUA` holds** (case C1 with `c0` not topped), carried along the jump path; at every level `u ≤ V`. -/
theorem c1LitUA_jump {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) : C1LitUA M ρ := by
  intro r L hlen hr q hq hqr hncl hun τ hτ Lc c0 hCL htop u hu g hg
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hkx : q - 1 < r + L := by omega
  have hx1 : M.length - 1 = r + L := by omega
  have hτ' : Cons (M.take (M.length - 1)) τ := by rw [hx1]; exact hτ
  have hG := good3_take_anyV3U I (Ctx.drop (by omega)) (by omega) hτ'
  rw [hx1] at hG
  have hTlen : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hkT : q - 1 < (M.take (r + L)).length := by rw [hTlen]; exact hkx
  have hrT : r < (M.take (r + L)).length := by rw [hTlen]; exact hrx
  have hcCL : c0 ∈ CL (M.take (r + L)) r := by rw [hCL]; simp
  have hcT := cl_mem_children hcCL
  have hEnd : Anc0 (M.take (r + L)) c0 (q - 1) :=
    Ytosk.WfTerm.anc0_take (AC2.anc_c0_qm1 hM hS I hlen hr hq hqr hncl hCL htop).2 (by omega)
  obtain ⟨hpq, hnqT, _⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hqT : q ∈ children (M.take (r + L)) r := by
    rw [children_take]
    exact List.mem_filter.mpr ⟨mem_children_iff.mpr ⟨by omega, hpq⟩, by simpa using hqx⟩
  have hcq : c0 ≠ q := by
    intro he
    subst c0
    exact hnqT (by simpa [CL] using (List.mem_filter.mp hcCL).2)
  have he0 : EndAt (M.take (r + L)) c0 (q - 1) := by
    refine ⟨hEnd.le, fun t hct htk => anc_between hEnd t hct htk, ?_⟩
    rw [show q - 1 + 1 = q by have := (mem_children hqT).1; omega]
    exact not_anc_sib hcT hqT hcq
  have hup := c1_upg_pred hM hS I hlen hr hq hqr hncl
  have hux : ∀ d, upg M (r + L - 1) = some d → d = r + L := by
    intro d hd
    rw [hun] at hd
    cases hd
  have hvk : τ.v (q - 1) = qnS M ρ r L q := by
    rw [v_upg_takeG I hlen hτ hG hux hup hqx]
    exact c_vqP_of_un hM hS I hlen hr hq hqr hun τ hτ
  have hk2 : entry (M.take (r + L)) 2 (q - 1) ≠ 1 := by
    rw [entry_take M 2 hkx]
    exact (upg_e12 hup).2
  change g ∈ comps u (add (ρ.v r)
    (omega (sumN (one :: ((children M q).filter (fun d => decide (d < r + L))).map (bumpTerm M ρ q))))) at hg
  rcases comps_add _ _ _ _ hg with hgV | hgW
  · exact Or.inl hgV
  right
  have hgvk : g ∈ comps u (τ.v (q - 1)) := by
    rw [hvk]
    exact c1_comps_add_right u hgW (ρ.v r)
  -- the structural invariants of the prefix
  have hR0N : R0P (M.take (r + L)) := R0P_take I.r0p _
  have hZ2N : Z2 (M.take (r + L)) := Z2_take I.z2 _
  have hBEN : BumpE2 (M.take (r + L)) := BumpE2_take I.be _
  have hR12N : R12 (M.take (r + L)) := R12_take I.r12 _
  have hUATN : UAT (M.take (r + L)) := UAT_take I.r0p I.z2 I.sd I.z1 I.uab _
  -- the level bound: `v_T(a) ≥ v_T(r) ≥ u` for every column below `r` in row 1
  have hvr : τ.v r = ρ.v r :=
    v_take_of_untopped I hlen hrx (topP_C hM hS I hlen hr hq hqr) hτ
  have hlevb : ∀ a, TRIO.le1 (M.take (r + L)) r a → ¬ τ.v a < u := by
    intro a hle
    have hle' : ρ.v r ≤ τ.v a := by
      rw [← hvr]
      exact v_le_of_le1 (vMono1_of hτ hG) (a + 1) r a (Nat.lt_succ_self _) hle
    exact not_lt.mpr (le_trans (not_lt.mp hu) hle')
  have hrc : Anc0 (M.take (r + L)) r c0 := anc0_of_child hcT
  have hguardK : TRIO.le1 (M.take (r + L)) r (q - 1) := by
    have hqM : q ∈ children M r := mem_children_iff.mpr ⟨by omega, hpq⟩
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
    exact le1_par1_up ⟨hrT, hrT, Relation.ReflTransGen.refl⟩ hp1T hkT
  have hle1_anc : ∀ a b, Anc0 (M.take (r + L)) r a → Anc0 (M.take (r + L)) a b →
      b < (M.take (r + L)).length → TRIO.le1 (M.take (r + L)) r b → TRIO.le1 (M.take (r + L)) r a := by
    intro a b hra hab hb hle
    have haN : a < (M.take (r + L)).length := Nat.lt_of_le_of_lt hab.le hb
    apply (le1_window haN hra).mpr
    intro y hry hya hyr
    exact (le1_window hb (hra.trans hab)).mp hle y hry (hya.trans hab) hyr
  -- the carried statement
  let S : Nat → Prop := fun e => g ∈ comps u (argT (M.take (r + L)) τ e) ∨
    (topped (M.take (r + L)) e = true ∧ g ∈ comps u (τ.v e))
  have hSo : ∀ e, e < (M.take (r + L)).length → TRIO.le1 (M.take (r + L)) r e → S e →
      g ∈ comps u (τ.o e) := by
    intro e he hle hSe
    rw [o_cl_eq hτ hG he]
    rcases hSe with harg | ⟨_, hval⟩
    · exact comps_psi_mem_of (hlevb e hle) (Or.inr (Or.inl harg))
    · exact comps_psi_mem_of (hlevb e hle) (Or.inr (Or.inr (Or.inl hval)))
  have hEndSub : ∀ a b t, EndAt (M.take (r + L)) a t → b ∈ children (M.take (r + L)) a →
      Anc0 (M.take (r + L)) b t → EndAt (M.take (r + L)) b t := by
    intro a b t hat hb hbt
    refine ⟨hbt.le, fun s hbs hst => anc_between hbt s hbs hst, ?_⟩
    intro h
    exact hat.2.2 ((anc0_of_child hb).trans h)
  have key : ∀ n,
      (∀ e d t, t - e = n → Anc0 (M.take (r + L)) c0 e → d ∈ children (M.take (r + L)) e →
        EndAt (M.take (r + L)) d t → children (M.take (r + L)) t = [] →
        entry (M.take (r + L)) 2 t ≠ 1 → TRIO.le1 (M.take (r + L)) r t → g ∈ comps u (τ.v t) →
        t < (M.take (r + L)).length →
        (∀ d' ∈ children (M.take (r + L)) e, d < d' →
          isUpg (M.take (r + L)) d' = true ∧ topped (M.take (r + L)) d' = true) → S e) ∧
      (∀ e t, t - e = n → Anc0 (M.take (r + L)) c0 e → EndAt (M.take (r + L)) e t →
        children (M.take (r + L)) t = [] → entry (M.take (r + L)) 2 t ≠ 1 →
        TRIO.le1 (M.take (r + L)) r t → g ∈ comps u (τ.v t) → t < (M.take (r + L)).length → S e) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hB : ∀ e d t, t - e = n → Anc0 (M.take (r + L)) c0 e → d ∈ children (M.take (r + L)) e →
          EndAt (M.take (r + L)) d t → children (M.take (r + L)) t = [] →
          entry (M.take (r + L)) 2 t ≠ 1 → TRIO.le1 (M.take (r + L)) r t → g ∈ comps u (τ.v t) →
          t < (M.take (r + L)).length →
          (∀ d' ∈ children (M.take (r + L)) e, d < d' →
            isUpg (M.take (r + L)) d' = true ∧ topped (M.take (r + L)) d' = true) → S e := by
        intro e d t hn hce hd hdt hleaf ht2 hlet hgt htN hlater
        have hed := (mem_children hd).1
        have hdN := (mem_children hd).2
        have hdt' : d ≤ t := hdt.1
        have hdtA : Anc0 (M.take (r + L)) d t := hdt.2.1 t hdt' le_rfl
        have hre : Anc0 (M.take (r + L)) r e := hrc.trans hce
        have hrd : Anc0 (M.take (r + L)) r d := hre.trans (anc0_of_child hd)
        have hled : TRIO.le1 (M.take (r + L)) r d := hle1_anc d t hrd hdtA htN hlet
        by_cases hbb : col (M.take (r + L)) d = bump (M.take (r + L)) e
        · -- a bump child: it is the last child of `e`
          have hdl : ∀ d' ∈ children (M.take (r + L)) e, d' ≤ d := by
            intro d' hd'
            by_contra hlt
            have hex : ∃ c, c ∈ children (M.take (r + L)) e ∧ d < c := ⟨d', hd', by omega⟩
            let c1 := Nat.find hex
            have hc1 : c1 ∈ children (M.take (r + L)) e ∧ d < c1 := Nat.find_spec hex
            have hmin : ∀ c, c < c1 → ¬ (c ∈ children (M.take (r + L)) e ∧ d < c) :=
              fun c hc => Nat.find_min hex hc
            obtain ⟨hU1, hT1⟩ := hlater c1 hc1.1 hc1.2
            obtain ⟨_, hu1⟩ := upg_prev_of_topped hUATN hU1 hT1
            obtain ⟨b, hb, hbEnd, _, hbmin⟩ := jump_sib hR0N hc1.1 hu1
            have hbd : b = d := by
              by_contra hne
              rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
              · have := hbmin d hd hlt'
                omega
              · exact hmin b (by have := hbEnd.1; omega) ⟨hb, hgt'⟩
            subst hbd
            exact no_jump_after_bump hR0N hZ2N hBEN hd hbb hc1.1 hu1 (hbEnd.2.1 _ hbEnd.1 le_rfl)
          obtain ⟨pre, hpre⟩ := c1_last_list (children_sorted (M.take (r + L)) e) hd hdl
          have hetop : topped (M.take (r + L)) e = true := by
            have hget : (children (M.take (r + L)) e).getLast? = some d := by
              rw [hpre, List.getLast?_append]
              simp
            unfold topped
            rw [hget]
            simpa using hbb
          have hd2 : entry (M.take (r + L)) 2 d = 1 := by
            have := congrArg (fun t : Nat × Nat × Nat => t.2.2) hbb
            exact this
          have hdt'' : d ≠ t := by
            intro h
            rw [h] at hd2
            exact ht2 hd2
          obtain ⟨c, hc, hct, hcl⟩ := c1_last_on_path hdt hdt'' htN
          have hdc := (mem_children hc).1
          have hcEnd := hEndSub d c t hdt hc hct
          have hcc : Anc0 (M.take (r + L)) c0 c := hce.trans ((anc0_of_child hd).trans (anc0_of_child hc))
          have hSc := (ih (t - c) (by omega)).2 c t rfl hcc hcEnd hleaf ht2 hlet hgt htN
          have hcN := (mem_children hc).2
          have hlec : TRIO.le1 (M.take (r + L)) r c :=
            hle1_anc c t (hrd.trans (anc0_of_child hc)) hct htN hlet
          have hgoc := hSo c hcN hlec hSc
          have he2 : entry (M.take (r + L)) 2 e = 1 := hBEN e d hd hbb
          have ha2 : entry (M.take (r + L)) 2 e ≠ 0 := by omega
          have ha1 : entry (M.take (r + L)) 1 e ≠ 0 := by
            intro h0
            have := hR12N e h0
            omega
          exact Or.inr ⟨hetop, bump_link_v hτ hG ha1 ha2 hd hbb hdl hc hcl hgoc⟩
        by_cases hcnt : Counted (M.take (r + L)) e d
        · -- a counted child: it is the last counted child of `e`
          have hdCL : d ∈ CL (M.take (r + L)) e := List.mem_filter.mpr ⟨hd, by simpa using hcnt⟩
          obtain ⟨pre, hpre⟩ := c1_last_list ((children_sorted (M.take (r + L)) e).filter _) hdCL
            (fun d' hd' => by
              by_contra hlt
              obtain ⟨hU', hT'⟩ := hlater d' (cl_mem_children hd') (by omega)
              have hc' := (List.mem_filter.mp hd').2
              have hc'' : Counted (M.take (r + L)) e d' := by simpa using hc'
              exact hc''.2 ⟨hU', hT'⟩)
          change CL (M.take (r + L)) e = pre ++ [d] at hpre
          have hSd := (ih (t - d) (by omega)).2 d t rfl (hce.trans (anc0_of_child hd)) hdt hleaf ht2
            hlet hgt htN
          left
          rcases hSd with harg | ⟨hdtop, hval⟩
          · rw [c1_arg_last_step hτ hG hpre]
            exact comps_step_of_arg (by have hot := hG.ot_o d hdN; rw [o_cl_eq hτ hG hdN] at hot; exact hot)
              (hlevb d hled) harg
          · have hdx : d < r + L := by rw [hTlen] at hdN; exact hdN
            have hmem := keep_topped I (by omega) hτ hG hpre hdx hdtop
            apply comps_of_mem_summands hmem
            rw [o_cl_eq hτ hG hdN]
            exact comps_psi_mem_of (hlevb d hled) (Or.inr (Or.inr (Or.inl hval)))
        · -- an upgrade target that is topped: jump to `d - 1`
          have hUT : isUpg (M.take (r + L)) d = true ∧ topped (M.take (r + L)) d = true := by
            by_contra hn
            exact hcnt ⟨hbb, fun h => hn h⟩
          obtain ⟨hd1, hu⟩ := upg_prev_of_topped hUATN hUT.1 hUT.2
          have hSd := (ih (t - d) (by omega)).2 d t rfl (hce.trans (anc0_of_child hd)) hdt hleaf ht2
            hlet hgt htN
          have hdx : d < r + L := by rw [hTlen] at hdN; exact hdN
          have hgvd : g ∈ comps u (τ.v d) := by
            rcases hSd with harg | ⟨_, hval⟩
            · rw [argT_topped I (by omega) hdx hUT.2] at harg
              simp [comps] at harg
            · exact hval
          obtain ⟨_, huM⟩ := upg_of_take hu
          have hvj : τ.v (d - 1) = τ.v d := v_upg_takeG I hlen hτ hG hux huM hdx
          have hed1 := upg_src_ne_par hR0N hd hu
          obtain ⟨b, hb, hbEnd, hleaf', hbmin⟩ := jump_sib hR0N hd hu
          have hd1N : d - 1 < (M.take (r + L)).length := by omega
          have hle1d1 : TRIO.le1 (M.take (r + L)) r (d - 1) := by
            have hdr : d ≠ r := by
              have := hre.le
              omega
            obtain ⟨m, hm, hlm⟩ := le1_par1_down hled hdr
            obtain ⟨m', hm1, hm2, _, _⟩ := upg_spec hu
            rw [hm] at hm2
            cases hm2
            exact le1_par1_up hlm hm1 hd1N
          refine (ih ((d - 1) - e) (by omega)).1 e b (d - 1) rfl hce hb hbEnd hleaf' (upg_e12 hu).2
            hle1d1 (by rw [hvj]; exact hgvd) hd1N ?_
          intro d' hd' hbd'
          have hdd' := hbmin d' hd' hbd'
          rcases Nat.eq_or_lt_of_le hdd' with heq | hlt
          · subst heq
            exact hUT
          · exact hlater d' hd' hlt
      refine ⟨hB, ?_⟩
      intro e t hn hce het hleaf ht2 hlet hgt htN
      by_cases het' : e = t
      · subst het'
        refine Or.inr ⟨?_, hgt⟩
        unfold topped
        rw [hleaf]
        rfl
      obtain ⟨b, hb, hbt, hbl⟩ := c1_last_on_path het het' htN
      exact hB e b t hn hce hb (hEndSub e b t het hb hbt) hleaf ht2 hlet hgt htN
        (fun d' hd' hlt => absurd (hbl d' hd') (by omega))
  have hleaf : children (M.take (r + L)) (q - 1) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact end_no_child he0 (by have := hEnd.le; omega) (by rw [hTlen]; exact hqx)
  have hc0T : c0 < (M.take (r + L)).length := (mem_children hcT).2
  have hS0 := (key (q - 1 - c0)).2 c0 (q - 1) rfl (Anc0.refl _) he0 hleaf hk2 hguardK hgvk hkT
  have harg0 : g ∈ comps u (argT (M.take (r + L)) τ c0) := by
    rcases hS0 with harg | ⟨htop', _⟩
    · exact harg
    · rw [htop] at htop'
      cases htop'
  change g ∈ comps u (argT (M.take (r + L)) τ r)
  rw [c1_arg_last_step hτ hG hCL]
  have hlec0 : TRIO.le1 (M.take (r + L)) r c0 := hle1_anc c0 (q - 1) hrc hEnd hkT hguardK
  exact comps_step_of_arg (by have hot := hG.ot_o c0 hc0T; rw [o_cl_eq hτ hG hc0T] at hot; exact hot)
    (hlevb c0 hlec0) harg0

/-- **`C1LitU` holds** (case C1 with `c0` not topped): `c1LitUA_jump`. -/
theorem c1LitU_jump {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) : C1LitU M ρ :=
  fun r L hlen hr q hq hqr hncl hun τ hτ Lc c0 hCL htop u _ hu =>
    c1LitUA_jump hM hS I Ctx r L hlen hr q hq hqr hncl hun τ hτ Lc c0 hCL htop u hu

end Ytosk.ACpF

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G ACpF

/-- `C1LitU` at every step context (`c1LitU_jump`). -/
theorem hLU_holds : T2AtV3 (fun M ρ => ACpF.C1LitU M ρ) :=
  fun _ _ _ C _ _ => c1LitU_jump C.std C.ne (coreW C.S C.I) C

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hC2PathR14 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR14 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR14 hInL hLev hLast2 hCopy hKG3

/-- **The top theorem without `hP`** (2026-12-11): `res43` with `C1LitU` proved (`hLU_holds`) and the C2 inputs
derived from `C2ChainPathR14` as in `res62`–`res66` (`BumpOnly` proved, `hBO_holds`). -/
theorem translation_order_res68
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res43 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hVF21_of_R11 hBXU2 hSib3
      (AC2.hC2PathR11_of_R12 (AC2.hC2PathR12_of_R13 (AC2.hC2PathR13_of_R14 AC2.hBO_holds hC2PathR14))))
    (AC2.hC2R4_of_cutB (AC2.hCutB_of_R11 hSib3
      (AC2.hC2PathR11_of_R12 (AC2.hC2PathR12_of_R13 (AC2.hC2PathR13_of_R14 AC2.hBO_holds hC2PathR14)))))
    hInL hLU_holds hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res78
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res53 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hVF21_of_R11 hBXU2 hSib3
      (AC2.hC2PathR11_of_R12 (AC2.hC2PathR12_of_R13 (AC2.hC2PathR13_of_R14 AC2.hBO_holds hC2PathR14))))
    (AC2.hC2R4_of_cutB (AC2.hCutB_of_R11 hSib3
      (AC2.hC2PathR11_of_R12 (AC2.hC2PathR12_of_R13 (AC2.hC2PathR13_of_R14 AC2.hBO_holds hC2PathR14)))))
    hInL hLU_holds hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.ACpF.keep_topped
#print axioms Ytosk.ACpF.jump_sib
#print axioms Ytosk.ACpF.no_jump_after_bump
#print axioms Ytosk.ACpF.c1LitU_jump
#print axioms Ytosk.V3Main.SeedPF.translation_order_res68
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res78
