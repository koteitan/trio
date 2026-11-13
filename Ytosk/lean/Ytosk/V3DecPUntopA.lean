import Ytosk.V3QRNoSwitchC

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

/-- Adjacent columns in the decP sibling chain agree without toppedness at c0. -/
theorem decPColEqU_holds {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q]) :
    ∀ Lc c0, CL (M.take (r + L)) r = Lc ++ [c0] →
    ∀ w w', w ∈ children M r → w' ∈ children M r → c0 ≤ w → w < w' → w' ≤ q →
      (∀ c ∈ children M r, ¬ (w < c ∧ c < w')) → col M w' = col M w := by
  intro Lc c0 hCL w w' hw hw' hc0w hww' hw'q hnb
  obtain ⟨hpq, hnqT, hxb⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hwx : w < r + L := by omega
  have hw'x : w' < r + L := by omega
  have he2r : entry M 2 r = 0 := (par2_facts I.z2 (by omega) hr).1
  -- A child after the last counted child is upgraded and topped in the prefix.
  have hafter : ∀ d, d ∈ children M r → c0 < d → d ≤ q →
      isUpg (M.take (r + L)) d = true ∧ topped (M.take (r + L)) d = true := by
    intro d hd hc0d hdq
    have hdx : d < r + L := by omega
    have hdN : d ∈ children (M.take (r + L)) r := by
      rw [children_take]
      exact List.mem_filter.mpr ⟨hd, by simpa using hdx⟩
    have hnc : ¬ Counted (M.take (r + L)) r d := by
      intro hc
      have hdCL : d ∈ CL (M.take (r + L)) r := List.mem_filter.mpr ⟨hdN, by simpa using hc⟩
      have hs : (CL (M.take (r + L)) r).Pairwise (· < ·) := (children_sorted _ r).filter _
      rw [hCL] at hdCL hs
      rcases List.mem_append.mp hdCL with hdL | hdlast
      · have := (List.pairwise_append.mp hs).2.2 d hdL c0 (by simp)
        omega
      · simp only [List.mem_singleton] at hdlast
        omega
    have hnotb : col M d ≠ bump M r := by
      intro hb
      have := I.be r d hd hb
      omega
    by_contra hn
    apply hnc
    exact ⟨by rw [col_take M hdx, bump_take M hrx]; exact hnotb, hn⟩
  -- Toppedness transfers to M, including q whose last child is x.
  have htopM : ∀ d, d < r + L → topped (M.take (r + L)) d = true → topped M d = true := by
    intro d hdx hdtop
    by_cases hdq : d = q
    · subst d
      have hxq : r + L ∈ children M q := mem_children_iff.mpr ⟨by omega, hq⟩
      unfold topped
      rw [children_split_x hlen hxq, List.getLast?_append]
      simp [hxb]
    · have hno : r + L ∉ children M d := by
        intro h
        have hp := (mem_children_iff.mp h).2
        rw [hq] at hp
        exact hdq (Option.some.inj hp).symm
      rw [← topped_take_eq hlen hdx hno]
      exact hdtop
  obtain ⟨hU, htopt'⟩ := hafter w' hw' (by omega) hw'q
  have htop' : topped M w' = true := htopM w' hw'x htopt'
  obtain ⟨i, hix, hui⟩ := (isUpg_take M (by omega) w').mp hU
  obtain ⟨m, hm1, hm2, hcoli, hcase⟩ := upg_spec hui
  have heq : w' = i + 1 := by
    rcases hcase with heq | ⟨hA, hlt⟩
    · exact heq
    · have hf := I.uat i w' hui (by omega)
      rw [htop'] at hf
      cases hf
  have hupg : upg M (w' - 1) = some w' := by
    rw [show w' - 1 = i by omega]
    exact hui
  have hmr : m = r := by
    apply anc0_eq_of_e0 (anc0_of_par M 1 m w' hm2) (anc0_of_child hw')
    have h0 := congrArg Prod.fst hcoli
    have h0r := I.r0p w' r (mem_children_iff.mp hw').2
    change entry M 0 w' = entry M 0 m + 1 at h0
    omega
  subst m
  have hp1i : par M 1 (w' - 1) = some r := by
    rw [show w' - 1 = i by omega]
    exact hm1
  have he : EndAt M w (w' - 1) := endAt_sib hw hw' hww' hnb
  have hAw : Anc0 M w (w' - 1) := he.2.1 _ he.1 le_rfl
  have hrw : r < w := (mem_children hw).1
  have he1eq : entry M 1 w = entry M 1 (w' - 1) := by
    have hR1 := (sInvXJ_std hM hS).1.r1s w r (mem_children_iff.mp hw).2
    have hlow := par1_entry_lt hp1i
    have hbet := par1_between hp1i w hAw hrw
    omega
  have he1' : entry M 1 w' = entry M 1 w := by
    have h1 := congrArg (fun c : Nat × Nat × Nat => c.2.1) hcoli
    change entry M 1 w' = entry M 1 i at h1
    rw [show i = w' - 1 by omega] at h1
    omega
  have he2' : entry M 2 w' = 1 := by
    have h2 := congrArg (fun c : Nat × Nat × Nat => c.2.2) hcoli
    change entry M 2 w' = entry M 2 r + 1 at h2
    omega
  have he0w : entry M 0 w = entry M 0 r + 1 := I.r0p w r (mem_children_iff.mp hw).2
  have he0' : entry M 0 w' = entry M 0 r + 1 := I.r0p w' r (mem_children_iff.mp hw').2
  -- Sibling decrease and equal rows 0 and 1 force row 2 of w to be 1.
  have hcle : colLe (col M w') (col M w) := by
    obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hw
    have hw'l2 : w' ∈ l2 := by
      have hmem : w' ∈ l1 ++ w :: l2 := by rw [← hsplit]; exact hw'
      rcases List.mem_append.mp hmem with hleft | hright
      · exfalso
        have hs := children_sorted M r
        rw [hsplit] at hs
        have := (List.pairwise_append.mp hs).2.2 w' hleft w (by simp)
        omega
      · rcases List.mem_cons.mp hright with heq | hmem
        · omega
        · exact hmem
    exact sib_le I.sd l2 l1 w hsplit w' hw'l2
  have he2w : entry M 2 w = 1 := by
    have hbound := I.z2 w
    change colLe (entry M 0 w', entry M 1 w', entry M 2 w')
      (entry M 0 w, entry M 1 w, entry M 2 w) at hcle
    unfold colLe at hcle
    simp only at hcle
    rw [he0w, he0', he1', he2'] at hcle
    omega
  change (entry M 0 w', entry M 1 w', entry M 2 w') =
    (entry M 0 w, entry M 1 w, entry M 2 w)
  rw [he0w, he0', he1', he2', he2w]

#print axioms decPColEqU_holds


/-- The untopped residual outside the case of adjacent c0 and childless-before-x q. -/
def DecPUntopR (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ Lc c0, CL (M.take (r + L)) r = Lc ++ [c0] →
    topped (M.take (r + L)) c0 = false →
    ((∃ d ∈ children M q, d < r + L) ∨ (∃ w ∈ children M r, c0 < w ∧ w < q)) →
    qnS M ρ r L q < τ.v c0

/-- Case A supplies the missing untopped bound. -/
theorem decPUntop_of_R {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hun : upg M (r + L - 1) = none) (h : DecPUntopR M ρ r L q) : DecPUntop M ρ r L q := by
  intro τ hτ Lc c0 hCL htop
  by_cases hrest : (∃ d ∈ children M q, d < r + L) ∨ (∃ w ∈ children M r, c0 < w ∧ w < q)
  · exact h τ hτ Lc c0 hCL htop hrest
  have hnoq : ∀ d ∈ children M q, ¬ d < r + L := fun d hd hdx => hrest (Or.inl ⟨d, hd, hdx⟩)
  have hnb : ∀ w ∈ children M r, ¬ (c0 < w ∧ w < q) := fun w hw hbet => hrest (Or.inr ⟨w, hw, hbet⟩)
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hx1 : M.length - 1 = r + L := by omega
  have hτ' : Cons (M.take (M.length - 1)) τ := by rw [hx1]; exact hτ
  have hG := good3_take_anyV3U I (Ctx.drop (by omega)) (by omega) hτ'
  rw [hx1] at hG
  obtain ⟨hpq, hnqT, hxb⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hc0CL : c0 ∈ CL (M.take (r + L)) r := by rw [hCL]; simp
  have hc0T := cl_mem_children hc0CL
  have hc0T' : c0 < (M.take (r + L)).length := (mem_children hc0T).2
  have hc0x : c0 < r + L := by rw [List.length_take] at hc0T'; omega
  have hc0M : c0 ∈ children M r := by
    rw [children_take] at hc0T; exact (List.mem_filter.mp hc0T).1
  have hpc0 : par M 0 c0 = some r := (mem_children_iff.mp hc0M).2
  have hcc0 : Counted (M.take (r + L)) r c0 := by
    have := (List.mem_filter.mp hc0CL).2; simpa using this
  have hc0q : c0 ≠ q := by rintro rfl; exact hnqT hcc0
  -- `q` is the largest child of `r`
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
  have hcol : col M q = col M c0 :=
    decPColEqU_holds hM hS I hlen hr hq hqr hncl Lc c0 hCL c0 q hc0M hqM le_rfl hc0lq le_rfl hnb
  have hxq : r + L ∈ children M q := mem_children_iff.mpr ⟨by omega, hq⟩
  have hqx1 : q + 1 = r + L := by
    have hfirst := first_child hxq
    have := hnoq (q + 1) hfirst
    omega
  have hNlen : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hc0non : children (M.take (r + L)) c0 ≠ [] := by
    intro hn
    unfold topped at htop
    rw [hn] at htop
    cases htop
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hc0non
  have hfT : c0 + 1 ∈ children (M.take (r + L)) c0 := first_child hd
  have hfM : c0 + 1 ∈ children M c0 := by
    rw [children_take] at hfT
    exact (List.mem_filter.mp hfT).1
  have hfx : c0 + 1 < r + L := by have := (mem_children hfT).2; rw [hNlen] at this; exact this
  have hfL : c0 + 1 < M.length := by omega
  have hflq : c0 + 1 < q := by
    have hne : c0 + 1 ≠ q := by
      intro heq
      have hA := anc0_of_child hfM
      rw [heq] at hA
      exact not_anc_sib hc0M hqM (by omega) hA
    omega
  have he0f : entry M 0 (c0 + 1) = entry M 0 c0 + 1 := I.r0p _ _ (mem_children_iff.mp hfM).2
  have he2q : entry M 2 q = 1 := by have := I.be q (r + L) hxq hxb; omega
  have he2c : entry M 2 c0 = 1 := by
    have he := congrArg (fun c : Nat × Nat × Nat => c.2.2) hcol
    change entry M 2 q = entry M 2 c0 at he
    omega
  have hbump : bump M q = bump M c0 := by
    have h0 := congrArg Prod.fst hcol
    have h1 := congrArg (fun c : Nat × Nat × Nat => c.2.1) hcol
    change entry M 0 q = entry M 0 c0 at h0
    change entry M 1 q = entry M 1 c0 at h1
    simp only [bump, h0, h1]
  have hxc : col M (r + L) = bump M c0 := hxb.trans hbump
  obtain ⟨l1, l2, hsplit⟩ := consec_split (children_sorted M r) hc0M hqM hc0lq hnb
  have hseq := S1_std hM r l1 l2 c0 q hsplit
  have hsubq : subT M q = [col M q, col M (r + L)] := by
    unfold subT
    rw [hqx1, List.drop_eq_getElem_cons (show r + L < M.length by omega),
      ← col_getElem' (show r + L < M.length by omega), List.drop_eq_nil_of_le (by omega)]
    rw [List.takeWhile_cons]
    have hp : decide (entry M 0 q < (col M (r + L)).1) = true := by
      rw [hxb]
      simp [bump]
    simp [hp]
  have hsubc : ∃ A, subT M c0 = col M c0 :: col M (c0 + 1) :: A := by
    unfold subT
    rw [List.drop_eq_getElem_cons hfL, ← col_getElem' hfL, List.takeWhile_cons]
    have hp : decide (entry M 0 c0 < (col M (c0 + 1)).1) = true := by
      change decide (entry M 0 c0 < entry M 0 (c0 + 1)) = true
      simp [he0f]
    simp only [hp, ↓reduceIte]
    exact ⟨_, rfl⟩
  obtain ⟨A, hsubc⟩ := hsubc
  rw [hsubc, hsubq] at hseq
  have hseqtail := (seqLtB_cons_false hseq).2 hcol.symm
  have hfalse := (seqLtB_cons_false hseqtail).1
  have hrev := colLtB_false hfalse
  have h1le := I.z1 c0 (c0 + 1) he2c hfM
  have h2le := I.z2 (c0 + 1)
  have hfbump : col M (c0 + 1) = bump M c0 := by
    rw [hxc, entry_col M (c0 + 1)] at hrev
    simp only [bump] at hrev
    have h1eq : entry M 1 (c0 + 1) = entry M 1 c0 := by omega
    have h2eq : entry M 2 (c0 + 1) = 1 := by omega
    rw [entry_col M (c0 + 1), he0f, h1eq, h2eq]
    rfl
  have hvr : τ.v r = ρ.v r :=
    v_take_of_untopped I hlen hrx (topP_C hM hS I hlen hr hq hqr) hτ
  have he1q : entry M 1 r < entry M 1 q := by
    have hp1x := par1_x_r (show r + L < M.length by omega) I.z2 I.z1 hr
    have hlt := par1_entry_lt hp1x
    have he := congrArg (fun c : Nat × Nat × Nat => c.2.1) hxb
    change entry M 1 (r + L) = entry M 1 q at he
    omega
  have he1c : entry M 1 r < entry M 1 c0 := by
    have he := congrArg (fun c : Nat × Nat × Nat => c.2.1) hcol
    change entry M 1 q = entry M 1 c0 at he
    omega
  have hp1c : par M 1 c0 = some r := par1_of_child hpc0 he1c
  let Y := sumN (one :: (children (M.take (r + L)) c0).map (bumpTerm (M.take (r + L)) τ c0))
  have hYlist : ∀ t ∈ one :: (children (M.take (r + L)) c0).map (bumpTerm (M.take (r + L)) τ c0),
      isOT t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact isOT_one
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
      exact isOT_bumpTerm hG c0 j
  have hYot : isOT Y = true := isOT_sumN _ hYlist
  have hbt : bumpTerm (M.take (r + L)) τ c0 (c0 + 1) =
      omega (sumN ((children (M.take (r + L)) (c0 + 1)).map τ.o)) := by
    unfold bumpTerm
    rw [if_pos (by rw [col_take M hfx, bump_take M hc0x]; exact hfbump)]
  have hbtpos : z < bumpTerm (M.take (r + L)) τ c0 (c0 + 1) := by
    rw [hbt]
    obtain ⟨s, y, he⟩ := omega_psi_form (sumN ((children (M.take (r + L)) (c0 + 1)).map τ.o))
    rw [he]
    exact T.z_lt_psi _ _ _
  obtain ⟨C, D, hchildren⟩ := List.append_of_mem hfT
  have hCOT : ∀ t ∈ one :: C.map (bumpTerm (M.take (r + L)) τ c0), isOT t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact isOT_one
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
      exact isOT_bumpTerm hG c0 j
  have hDOT : ∀ t ∈ D.map (bumpTerm (M.take (r + L)) τ c0), isOT t = true := by
    intro t ht
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    exact isOT_bumpTerm hG c0 j
  have hbtOT := isOT_bumpTerm hG c0 (c0 + 1)
  have hlt : sumN [one] < Y := by
    have hpre : sumN [one] ≤ sumN (one :: C.map (bumpTerm (M.take (r + L)) τ c0)) :=
      le_sumN_append [one] _ (by simpa using isOT_one) (fun t ht => hCOT t (List.mem_cons_of_mem _ ht))
    have hstrict := sumN_lt_snoc hCOT hbtOT hpre hbtpos
    apply lt_of_lt_of_le hstrict
    have happ := le_sumN_append
      ((one :: C.map (bumpTerm (M.take (r + L)) τ c0)) ++ [bumpTerm (M.take (r + L)) τ c0 (c0 + 1)])
      (D.map (bumpTerm (M.take (r + L)) τ c0))
      (fun t ht => by
        rcases List.mem_append.mp ht with ht | ht
        · exact hCOT t ht
        · simp only [List.mem_singleton] at ht
          rw [ht]; exact hbtOT) hDOT
    simpa only [Y, hchildren, List.map_append, List.map_cons, List.cons_append, List.append_assoc,
      List.singleton_append] using happ
  have hV : isOT (ρ.v r) = true := I.good.ot_v r (by omega)
  have hvc : τ.v c0 = add (ρ.v r) (omega Y) := by
    rw [(hτ c0 hc0T').2]
    unfold vRhs
    rw [entry_take M 1 hc0x, entry_take M 2 hc0x, if_neg (by omega), if_neg (by omega),
      par_take M 1 c0 hc0x, hp1c]
    change sf (add (τ.v r) (omega Y)) = add (ρ.v r) (omega Y)
    rw [hvr, sf_ot (isOT_add hV (isOT_omega hYot))]
  have hfilter : (children M q).filter (fun d => decide (d < r + L)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro d hd
    simpa using hnoq d hd
  rw [hvc, qnS, hfilter]
  exact add_lt_add_left _ (omega_lt_omega (isOT_sumN _ (by simpa using isOT_one)) hYot hlt)

#print axioms decPUntop_of_R

/-- Seed residuals with the adjacent-childless case removed from the untopped bound. -/
structure SeedPFResV3R15 (M : Mat) (ρ : Valn) : Prop where
  qr : ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some r →
    (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] → QRNoSwitchC M ρ r L Lc
  C1ut : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → DecPUntopR M ρ r L q
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r

theorem seedPFResV3R14_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedPFResV3R15 M ρ) : SeedPFResV3R14 M ρ :=
  ⟨h.qr, fun r L q hlen hr hq hqr hncl hun =>
    decPUntop_of_R hM hS I Ctx hlen hr hq hqr hncl hun (h.C1ut r L q hlen hr hq hqr hncl hun),
    h.C2r⟩

/-- `SeedVFResV3R16` with `SeedPFResV3R15`. -/
structure SeedVFResV3R17 (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R15 M ρ
  qnDomF : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r

theorem seedVFResV3R16_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R17 M ρ) : SeedVFResV3R16 M ρ :=
  ⟨seedPFResV3R14_of hM hS I Ctx h.pf, h.qnDomF, h.C2r⟩

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF17 : T2AtV3 (fun M ρ => SeedVFResV3R17 M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF17 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG

/-- **Order preservation of the translation below SRO** from the current residuals (`SeedVFResV3R17`). -/
theorem translation_order_res22
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res21 hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R16_of C.std C.ne (coreW C.S C.I) C (hVF17 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt

/-- **Surjectivity of the translation below SRO** from the current residuals and `EvalFSNZ 2`. -/
theorem translation_surj_res22 (hFS : EvalFSNZ 2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res21 hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R16_of C.std C.ne (coreW C.S C.I) C (hVF17 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hFS hot hvN hlt

end

#print axioms translation_order_res22
#print axioms translation_surj_res22

end Ytosk.V3Main.SeedPF
