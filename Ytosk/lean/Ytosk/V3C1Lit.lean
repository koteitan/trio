import Ytosk.V3ACpFSeedCLit
import Ytosk.V3DecPShape
import Ytosk.V3DecPSplit2
import Ytosk.V3DecPTop

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- Addition preserves every literal component of its right argument. -/
theorem c1_comps_add_right (u : T) {W g : T} (hg : g ∈ comps u W) : ∀ V : T, g ∈ comps u (add V W)
  | z => by simpa [add] using hg
  | psi d e f => by
    cases W with
    | z => simp [comps] at hg
    | psi a b c =>
      simp only [add]
      split
      · exact hg
      · simp only [comps, List.mem_append]; right; exact c1_comps_add_right u hg f

/-- Omega retains literal components of the last summand. -/
theorem c1_comps_last_omega {x u g : T} (hx : isOT x = true)
    (hg : g ∈ comps u (last x)) : g ∈ comps u (omega x) := by
  have hfull : g ∈ comps u x := by
    rw [← init_app_last x, comps_app]
    exact List.mem_append_right _ hg
  by_cases hE : x < E0
  · rw [omega_small hE]
    by_cases hu : u = z
    · subst u
      exact comps_psi_mem_of (T.not_lt_z _) (Or.inr (Or.inl hfull))
    · have hlev : lev x = z := le_antisymm
        (by simpa only [E0, lev] using lev_le_of_le (le_of_lt hE)) (z_le _)
      have hz : z < u := by cases u with | z => exact False.elim (hu rfl) | psi => exact z_lt_psi _ _ _
      have hn : comps u x = [] := comps_eq_nil_of_lev (fun q hq => lt_of_le_of_lt
        (by have hh : lev (head x) = lev x := by cases x <;> rfl
            simpa only [hh] using lev_le_of_le (summands_le_head hx q hq))
        (by rw [hlev]; exact hz))
      rw [hn] at hfull
      simp at hfull
  · cases x with
    | z => simp [last, comps] at hg
    | psi s b c =>
      by_cases hsu : s < u
      · have hn : comps u (psi s b c) = [] := comps_eq_nil_of_lev
          (fun q hq => lt_of_le_of_lt
            (by simpa only [lev, head] using lev_le_of_le (summands_le_head hx q hq)) hsu)
        rw [hn] at hfull
        simp at hfull
      · rw [omega_big hx hE]
        by_cases hlo : (split b (psi (succ s) z z)).2 = z
        · rw [if_pos hlo]
          cases c with
          | z =>
            have hb : (split b (psi (succ s) z z)).1 = b := by
              have h := split_app (psi (succ s) z z) b
              rw [hlo, app_z_right] at h
              exact h
            simpa only [hb, app_z_right, last] using hg
          | psi d e f =>
            have htail : g ∈ comps u (psi d e f) := by
              rw [← init_app_last (psi d e f), comps_app]
              exact List.mem_append_right _ hg
            apply comps_psi_mem_of hsu
            right; left
            rw [comps_app]
            exact List.mem_append_right _ htail
        · rw [if_neg hlo]
          apply comps_psi_mem_of hsu
          right; left
          rw [comps_app]
          exact List.mem_append_right _ hfull

/-- The last single summand remains the last summand of a normalized sum. -/
theorem c1_last_sum {l : List T} {t : T} (hl : ∀ w ∈ l, isOT w = true) (ht : Single t) :
    last (sumN (l ++ [t])) = t := by
  rw [sumN_snoc_add hl ht.1]
  obtain ⟨s, y, rfl⟩ := ht.2
  obtain ⟨P, hP, _⟩ := add_eq_app_prefix (sumN l) (psi s y z)
  rw [hP, last_app P (by simp)]
  rfl

theorem c1_comps_snoc_omega {l : List T} {t u g : T}
    (hl : ∀ w ∈ l, isOT w = true) (ht : Single t) (hg : g ∈ comps u t) :
    g ∈ comps u (omega (sumN (l ++ [t]))) := by
  apply c1_comps_last_omega (isOT_sumN _ (by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hl w hw
    · simp only [List.mem_singleton] at hw
      simpa [hw] using ht.1))
  rwa [c1_last_sum hl ht]

theorem c1_last_list {l : List Nat} {b : Nat} (hs : l.Pairwise (· < ·))
    (hb : b ∈ l) (hmax : ∀ d ∈ l, d ≤ b) : ∃ pre, l = pre ++ [b] := by
  obtain ⟨pre, post, he⟩ := List.append_of_mem hb
  cases post with
  | nil => exact ⟨pre, he⟩
  | cons d post =>
    have hd : d ∈ l := by rw [he]; simp
    have hdb := hmax d hd
    rw [he] at hs
    have hbd := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 d (by simp)
    omega

theorem c1_desc_le_end {M : Mat} {w e d : Nat} (he : EndAt M w e) (hd : Anc0 M w d) : d ≤ e := by
  by_contra hn
  exact he.2.2 (anc_between hd (e + 1) (by have := he.1; omega) (by omega))

def C1TopNoKid (M : Mat) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ Lc c0, CL (M.take (r + L)) r = Lc ++ [c0] → topped (M.take (r + L)) c0 = true → CL (M.take (r + L)) c0 = []

def C1LitU (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ →
    ∀ Lc c0, CL (M.take (r + L)) r = Lc ++ [c0] → topped (M.take (r + L)) c0 = false →
    ∀ u, LevAt (M.take (r + L)) τ r u → ¬ lt (ρ.v r) u = true →
      ∀ g ∈ comps u (qnS M ρ r L q), g ∈ comps u (ρ.v r) ∨ g ∈ comps u (t2X1 M r L τ)

theorem c1Lit_top {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hNK : C1TopNoKid M)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hun : upg M (r + L - 1) = none) {τ : Valn} (hτ : Cons (M.take (r + L)) τ)
    {Lc : List Nat} {c0 : Nat} (hCL : CL (M.take (r + L)) r = Lc ++ [c0])
    (htop : topped (M.take (r + L)) c0 = true) :
    ∀ u, LevAt (M.take (r + L)) τ r u → ¬ lt (ρ.v r) u = true →
      ∀ g ∈ comps u (qnS M ρ r L q), g ∈ comps u (ρ.v r) ∨ g ∈ comps u (t2X1 M r L τ) := by
  intro u hlev hu g hg
  have hx : r + L + 1 = M.length := hlen
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hx1 : M.length - 1 = r + L := by omega
  have hτ' : Cons (M.take (M.length - 1)) τ := by rw [hx1]; exact hτ
  have hG := good3_take_anyV3U I (Ctx.drop (by omega)) (by omega) hτ'
  rw [hx1] at hG
  obtain ⟨hpq, hnqT, hxb⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hux : ∀ c, upg M (r + L - 1) = some c → c = r + L := by
    intro c hc; rw [hun] at hc; cases hc
  -- `c₀` is a child of `r` below `x`
  have hc0CL : c0 ∈ CL (M.take (r + L)) r := by rw [hCL]; simp
  have hc0T := cl_mem_children hc0CL
  have hc0T' : c0 < (M.take (r + L)).length := (mem_children hc0T).2
  have hc0x : c0 < r + L := by rw [List.length_take] at hc0T'; omega
  have hc0M : c0 ∈ children M r := by
    rw [children_take] at hc0T; exact (List.mem_filter.mp hc0T).1
  have hcc0 : Counted (M.take (r + L)) r c0 := by
    have := (List.mem_filter.mp hc0CL).2; simpa using this
  have hc0q : c0 ≠ q := by rintro rfl; exact hnqT hcc0
  have hqM : q ∈ children M r := mem_children_iff.mpr ⟨by omega, hpq⟩
  have hxr : r + L ∉ children M r := fun h => by
    have := (mem_children_iff.mp h).2; rw [hq] at this; cases this; exact hqr rfl
  have hmax : ∀ d ∈ children M r, d ≤ q := by
    intro d hd
    by_contra hlt
    have hdl := (mem_children hd).2
    have hdx : d ≠ r + L := fun e => hxr (e ▸ hd)
    have hpd := (mem_children_iff.mp hd).2
    have h1 := ((par0_spec M).mp hpd).2.2 q (by omega) (by omega)
    have h2 := ((par0_spec M).mp hq).2.1
    have h3 := ((par0_spec M).mp hq).2.2 d (by omega) (by omega)
    omega
  have hc0lq : c0 < q := lt_of_le_of_ne (hmax c0 hc0M) hc0q
  have he1q : entry M 1 r < entry M 1 q := by
    have h1 := par1_entry_lt (par1_x_r (by omega) I.z2 I.z1 hr)
    have : entry M 1 (r + L) = entry M 1 q := by
      have : entry M 1 (r + L) = (col M (r + L)).2.1 := rfl; rw [this, hxb]; rfl
    omega
  -- a child `w < q` of `r` has `e₁ w ≥ e₁ q`, so `P₁ w = r`
  have hp1 : ∀ w ∈ children M r, w < q → par M 1 w = some r ∧ entry M 1 w ≠ 0 := by
    intro w hw hwq
    obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hw
    have hql2 : q ∈ l2 := by
      have hqm : q ∈ l1 ++ w :: l2 := by rw [← hsplit]; exact hqM
      rcases List.mem_append.mp hqm with h | h
      · exfalso
        have hs := children_sorted M r
        rw [hsplit] at hs
        have := (List.pairwise_append.mp hs).2.2 q h w (by simp)
        omega
      · rcases List.mem_cons.mp h with h | h
        · omega
        · exact h
    have hcle := sib_le I.sd l2 l1 w hsplit q hql2
    have hpw : par M 0 w = some r := (mem_children_iff.mp hw).2
    have he1w : entry M 1 q ≤ entry M 1 w := by
      unfold colLe at hcle
      have e0q : (col M q).1 = entry M 0 q := rfl
      have e0c : (col M w).1 = entry M 0 w := rfl
      have e1q : (col M q).2.1 = entry M 1 q := rfl
      have e1c : (col M w).2.1 = entry M 1 w := rfl
      rw [e0q, e0c, e1q, e1c, I.r0p q r hpq, I.r0p w r hpw] at hcle
      omega
    exact ⟨par1_of_child hpw (by omega), by omega⟩

  have hsh := decPShape2_of_colEq hM hS I hlen hr hq hqr hncl
    (decPColEq_holds hM hS I hlen hr hq hqr hncl)
  have hTlen : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hvr : τ.v r = ρ.v r :=
    v_take_of_untopped I hlen hrx (topP_C hM hS I hlen hr hq hqr) hτ
  have hV : isOT (ρ.v r) = true := I.good.ot_v r (by omega)
  let W := omega (sumN (one :: ((children M q).filter (fun d => decide (d < r + L))).map (bumpTerm M ρ q)))
  change g ∈ comps u (add (ρ.v r) W) at hg
  rcases comps_add u (ρ.v r) W g hg with hgV | hgW
  · exact Or.inl hgV
  right
  have key : ∀ n w, q - w = n → w ∈ children M r → c0 ≤ w → w ≤ q →
      qnS M ρ r L q ≤ τ.v w ∧ ∀ g ∈ comps u W, g ∈ comps u (τ.v w) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hwn hw hc0w hwq
      rcases Nat.eq_or_lt_of_le hwq with rfl | hwq'
      · have hvq := c_vqP_of_un hM hS I hlen hr hq hqr hun τ hτ
        refine ⟨le_of_eq hvq.symm, ?_⟩
        intro g hg
        rw [hvq]
        exact c1_comps_add_right u hg (ρ.v r)
      obtain ⟨w', hw', hww', hw'q, hnb⟩ := next_child hw hqM hwq'
      obtain ⟨b, hb, hbx, hbb, hkb, hupk⟩ := hsh Lc c0 hCL htop w w' hw hw' hc0w hww' hw'q hnb
      have hIH := ih (q - w') (by omega) w' rfl hw' (by omega) hw'q
      have hw'x : w' < r + L := by omega
      have hvkeq : τ.v (w' - 1) = τ.v w' := v_upg_takeG I hx hτ hG hux hupk hw'x
      have hvk : qnS M ρ r L q ≤ τ.v (w' - 1) := by rw [hvkeq]; exact hIH.1
      have hwx : w < r + L := by omega
      obtain ⟨hp1w, he1w⟩ := hp1 w hw hwq'
      have he2w : entry M 2 w ≠ 0 := by have := I.be w b hb hbb; omega
      have hkx : w' - 1 < r + L := by omega
      have hlt := decP_step hM hS I Ctx hlen hr hq hqr hτ hwx hp1w he1w he2w hb hbx hbb hkb hkx hvk
      refine ⟨le_of_lt hlt, ?_⟩
      intro g hg
      have hgk : g ∈ comps u (τ.v (w' - 1)) := by rw [hvkeq]; exact hIH.2 g hg
      have hku : ¬ τ.v (w' - 1) < u := not_lt.mpr
        (le_trans (not_lt.mp hu) (le_trans (le_of_lt (qnS_gt M ρ r L q)) hvk))
      have hgo : g ∈ comps u (τ.o (w' - 1)) := by
        rw [o_cl_eq hτ hG (by rw [hTlen]; exact hkx)]
        exact comps_psi_mem_of hku (Or.inr (Or.inr (Or.inl hgk)))
      have he : EndAt M w (w' - 1) := endAt_sib hw hw' hww' hnb
      have hbmax : ∀ d ∈ children M w, d ≤ b := by
        intro d hd
        by_contra hn
        have hdle : d ≤ w' - 1 := c1_desc_le_end he (anc0_of_child hd)
        exact not_anc_sib hb hd (by omega)
          (anc_between (anc0_of_child hkb) d (by omega) hdle)
      have hkmax : ∀ d ∈ children M b, d ≤ w' - 1 := by
        intro d hd
        exact c1_desc_le_end he ((anc0_of_child hb).trans (anc0_of_child hd))
      have hbT : b ∈ children (M.take (r + L)) w := by
        rw [children_take]
        exact List.mem_filter.mpr ⟨hb, by simpa using hbx⟩
      have hkT : w' - 1 ∈ children (M.take (r + L)) b := by
        rw [children_take]
        exact List.mem_filter.mpr ⟨hkb, by simpa using hkx⟩
      obtain ⟨preB, hpreB⟩ := c1_last_list (children_sorted (M.take (r + L)) w) hbT (by
        intro d hd
        rw [children_take] at hd
        exact hbmax d (List.mem_filter.mp hd).1)
      obtain ⟨preK, hpreK⟩ := c1_last_list (children_sorted (M.take (r + L)) b) hkT (by
        intro d hd
        rw [children_take] at hd
        exact hkmax d (List.mem_filter.mp hd).1)
      let G0 := sumN ((children (M.take (r + L)) b).map τ.o)
      let Y := sumN (one :: (children (M.take (r + L)) w).map (bumpTerm (M.take (r + L)) τ w))
      have hGo : isOT G0 = true := isOT_sumN _ (by
        intro t ht
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
        exact hG.ot_o d (mem_children hd).2)
      have hYlist : ∀ t ∈ one :: (children (M.take (r + L)) w).map (bumpTerm (M.take (r + L)) τ w),
          isOT t = true := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact isOT_one
        · obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht
          exact isOT_bumpTerm hG w d
      have hYo : isOT Y = true := isOT_sumN _ hYlist
      have hGcomp : g ∈ comps u (omega G0) := by
        dsimp [G0]
        rw [hpreK, List.map_append]
        simp only [List.map_cons, List.map_nil]
        apply c1_comps_snoc_omega
        · intro t ht
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
          apply hG.ot_o d
          have : d ∈ children (M.take (r + L)) b := by rw [hpreK]; simp [hd]
          exact (mem_children this).2
        · exact single_o hτ hG (by rw [hTlen]; exact hkx)
        · exact hgo
      have hbt : bumpTerm (M.take (r + L)) τ w b = omega G0 := by
        unfold bumpTerm
        rw [if_pos (by rw [col_take M hbx, bump_take M hwx]; exact hbb)]
      have hYsplit : one :: (children (M.take (r + L)) w).map (bumpTerm (M.take (r + L)) τ w) =
          (one :: preB.map (bumpTerm (M.take (r + L)) τ w)) ++ [omega G0] := by
        rw [hpreB, List.map_append]
        simp only [List.map_cons, List.map_nil, hbt]
        rfl
      have hYcomp : g ∈ comps u (omega Y) := by
        dsimp [Y]
        rw [hYsplit]
        apply c1_comps_snoc_omega
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact isOT_one
          · obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht
            exact isOT_bumpTerm hG w d
        · exact ⟨isOT_omega hGo, omega_single _⟩
        · exact hGcomp
      have hvw : τ.v w = add (ρ.v r) (omega Y) := by
        rw [(hτ w (by rw [hTlen]; exact hwx)).2]
        unfold vRhs
        rw [entry_take M 1 hwx, entry_take M 2 hwx, if_neg he1w, if_neg he2w,
          par_take M 1 w hwx, hp1w]
        change sf (add (τ.v r) (omega Y)) = add (ρ.v r) (omega Y)
        rw [hvr, sf_ot (isOT_add hV (isOT_omega hYo))]
      rw [hvw]
      exact c1_comps_add_right u hYcomp (ρ.v r)
  have hkey := key (q - c0) c0 rfl hc0M le_rfl (le_of_lt hc0lq)
  have hgc0 := hkey.2 g hgW
  have hNo := hNK r L hlen hr q hq hqr hncl hun Lc c0 hCL htop
  have hoc0 : τ.o c0 = psi (τ.v c0) z z := by
    rw [o_cl_eq hτ hG hc0T', hNo]
    rfl
  have hgoc0 : g ∈ comps u (τ.o c0) := by
    rw [hoc0]
    exact comps_psi_mem_of (not_lt.mpr
      (le_trans (not_lt.mp hu) (le_trans (le_of_lt (qnS_gt M ρ r L q)) hkey.1)))
      (Or.inr (Or.inr (Or.inl hgc0)))
  obtain ⟨hs, hp⟩ := cl_vals hτ hG (by rw [hTlen]; exact hrx)
  have hmap : (CL (M.take (r + L)) r).map τ.o = Lc.map τ.o ++ [psi (τ.v c0) z z] := by
    rw [hCL, List.map_append]
    simp only [List.map_cons, List.map_nil, hoc0]
  rw [hmap] at hs hp
  have hX : t2X1 M r L τ = add (spArg (τ.v r) z (sumN (Lc.map τ.o))) (psi (τ.v c0) z z) := by
    unfold t2X1
    rw [hmap, spArg_snoc hs hp, step, if_neg (by
      intro h
      exact T.not_lt_z _ h.1)]
  rw [hX]
  rw [hoc0] at hgoc0
  exact c1_comps_add_right u hgoc0 _

theorem c1Lit_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hNK : C1TopNoKid M) (hU : C1LitU M ρ) : C1Lit M ρ := by
  intro r L hlen hr q hq hqr hncl hun τ hτ
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hq' : par M 0 (r + L) = some (r + (q - r)) := by
    have hpq := par0_q_t2 hM hS I hlen hr hq hqr
    have := par_lt M 0 q r hpq
    rw [show r + (q - r) = q by omega]
    exact hq
  have hpq' : par M 0 (r + (q - r)) = some r := by
    have hpq := par0_q_t2 hM hS I hlen hr hq hqr
    have := par_lt M 0 q r hpq
    rw [show r + (q - r) = q by omega]
    exact hpq
  obtain ⟨_, _, _, _, hCLne⟩ := t2_qn_struct hX hJ hlen hr hq' (by
    have := par_lt M 0 q r (par0_q_t2 hM hS I hlen hr hq hqr)
    omega) hpq'
  have hCLT : CL (M.take (r + L)) r ≠ [] := by
    rw [← cl_C hM hS I hlen hr hq hqr hncl hun]
    exact hCLne
  rcases (CL (M.take (r + L)) r).eq_nil_or_concat with hnil | ⟨Lc, c0, hlast⟩
  · exact False.elim (hCLT hnil)
  rw [List.concat_eq_append] at hlast
  cases ht : topped (M.take (r + L)) c0 with
  | false => exact hU r L hlen hr q hq hqr hncl hun τ hτ Lc c0 hlast ht
  | true => exact c1Lit_top hM hS I Ctx hNK hlen hr hq hqr hncl hun hτ hlast ht

end Ytosk.ACpF

#print axioms Ytosk.ACpF.c1Lit_top
#print axioms Ytosk.ACpF.c1Lit_of
