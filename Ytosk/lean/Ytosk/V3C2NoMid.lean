import Ytosk.V3C2BumpOnlyStd

/-!
**No child of `r` lies between an untopped `c₀` and `q`** (2026-12-11).

Setting of `decPColEqU_holds` (both C1 and C2: `x = r + L` the last column, `P_2(x) = r`, `P_0(x) = q ≠ r`, `q` not
the last counted child of `r`), `CL_T(r) = Lc ++ [c₀]` with `T = M.take x` and `c₀` not topped in `T`.

Suppose a child `w` of `r` with `c₀ < w < q`. Let `b₁` be the child of `r` right after `c₀` and `b₂ ≤ q` the one
right after `b₁`. The children of `r` after `c₀` up to `q` are upgraded from the previous column and topped
(`after_c0_facts`, the first half of `decPColEqU_holds`), and adjacent ones have equal columns (`decPColEqU_holds`).
- `b₁` is topped and `b₂ − 1` (the last column of its subtree) has `P_1 = r`, row 1 that of `b₁` and row 2 not `1`;
  so `b₁` has children, its last child `bb` is its bump child, `b₂ − 1` lies below `bb` and is not `bb`, and the
  child `d` of `bb` towards `b₂ − 1` has row 1 at least that of `b₁`. `BumpOnly` gives `children(b₁) = [bb]`,
  `bb = b₁ + 1`, and the first child `bb + 1` of `bb` has row 1 at least that of `d`.
- `c₀` has the column of `b₁` and is not topped. `S1` on the adjacent siblings `c₀`, `b₁`: the second columns give
  `col(c₀ + 1) = bump(c₀)`, the third column of `subT(c₀)` exists and is a child `c₀ + 2` of `c₀ + 1` with row 1 at
  least that of `c₀`. `BumpLeaf` then makes `c₀ + 1` the last child of `c₀`, so `c₀` is topped: a contradiction.
-/

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G V3Main V3Main.SeedPF AQS

theorem upg_e2_ne {M : Mat} {n k : Nat} (h : upg M n = some k) : entry M 2 n ≠ 1 := by
  intro he
  unfold upg at h
  rw [if_pos (Or.inr (Or.inl he))] at h
  cases h

/-- A column of the subtree of `a` heads the rest of the subtree. -/
theorem takeWhile_drop_cons {M : Mat} {a i : Nat} (hi : i < M.length) (he : entry M 0 a < entry M 0 i) :
    (M.drop i).takeWhile (fun q => decide (entry M 0 a < q.1)) =
      col M i :: (M.drop (i + 1)).takeWhile (fun q => decide (entry M 0 a < q.1)) := by
  rw [List.drop_eq_getElem_cons hi, ← col_getElem' hi, List.takeWhile_cons]
  have hp : decide (entry M 0 a < (col M i).1) = true := by
    change decide (entry M 0 a < entry M 0 i) = true
    simp [he]
  simp only [hp, ↓reduceIte]

/-- The head of a nonempty rest of a subtree. -/
theorem takeWhile_drop_head {M : Mat} {a i : Nat} {t : Nat × Nat × Nat} {T' : Mat}
    (h : (M.drop i).takeWhile (fun q => decide (entry M 0 a < q.1)) = t :: T') :
    i < M.length ∧ t = col M i ∧ entry M 0 a < entry M 0 i := by
  by_cases hl : i < M.length
  · by_cases hp : entry M 0 a < entry M 0 i
    · rw [takeWhile_drop_cons hl hp] at h
      exact ⟨hl, (List.cons.inj h).1.symm, hp⟩
    · rw [List.drop_eq_getElem_cons hl, ← col_getElem' hl, List.takeWhile_cons] at h
      have hd : decide (entry M 0 a < (col M i).1) = false := by
        change decide (entry M 0 a < entry M 0 i) = false
        simp [hp]
      simp [hd] at h
  · rw [List.drop_eq_nil_of_le (by omega)] at h
    simp at h

/-- The next child of `r` after `c`, when some child after `c` exists. -/
theorem next_sib {M : Mat} {r c d : Nat} (_hc : c ∈ children M r) (hd : d ∈ children M r) (hcd : c < d) :
    ∃ b ∈ children M r, c < b ∧ b ≤ d ∧ ∀ e ∈ children M r, ¬ (c < e ∧ e < b) := by
  have hex : ∃ b, b ∈ children M r ∧ c < b := ⟨d, hd, hcd⟩
  have hb := Nat.find_spec hex
  refine ⟨Nat.find hex, hb.1, hb.2, Nat.find_min' hex ⟨hd, hcd⟩, ?_⟩
  intro e he ⟨hce, heb⟩
  exact Nat.find_min hex heb ⟨he, hce⟩

/-- **The children of `r` after the last counted child `c₀` up to `q`** are topped in `M` and upgraded from the
previous column, with `P_1 = r` there and row 2 equal to `1` (the first half of `decPColEqU_holds`). -/
theorem after_c0_facts {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    {Lc : List Nat} {c0 : Nat} (hCL : CL (M.take (r + L)) r = Lc ++ [c0])
    {w' : Nat} (hw' : w' ∈ children M r) (hc0w' : c0 < w') (hw'q : w' ≤ q) :
    topped M w' = true ∧ upg M (w' - 1) = some w' ∧ par M 1 (w' - 1) = some r ∧
      entry M 2 w' = 1 := by
  obtain ⟨_, _, hxb⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hw'x : w' < r + L := by omega
  have he2r : entry M 2 r = 0 := (par2_facts I.z2 (by omega) hr).1
  have hdN : w' ∈ children (M.take (r + L)) r := by
    rw [children_take]
    exact List.mem_filter.mpr ⟨hw', by simpa using hw'x⟩
  have hnc : ¬ Counted (M.take (r + L)) r w' := by
    intro hc
    have hdCL : w' ∈ CL (M.take (r + L)) r := List.mem_filter.mpr ⟨hdN, by simpa using hc⟩
    have hs : (CL (M.take (r + L)) r).Pairwise (· < ·) := (children_sorted _ r).filter _
    rw [hCL] at hdCL hs
    rcases List.mem_append.mp hdCL with hdL | hdlast
    · have := (List.pairwise_append.mp hs).2.2 w' hdL c0 (by simp)
      omega
    · simp only [List.mem_singleton] at hdlast
      omega
  have hnotb : col M w' ≠ bump M r := by
    intro hb
    have := I.be r w' hw' hb
    omega
  have hUT : isUpg (M.take (r + L)) w' = true ∧ topped (M.take (r + L)) w' = true := by
    by_contra hn
    apply hnc
    exact ⟨by rw [col_take M hw'x, bump_take M hrx]; exact hnotb, hn⟩
  have htop' : topped M w' = true := by
    by_cases hdq : w' = q
    · subst w'
      have hxq : r + L ∈ children M q := mem_children_iff.mpr ⟨by omega, hq⟩
      unfold topped
      rw [children_split_x hlen hxq, List.getLast?_append]
      simp [hxb]
    · have hno : r + L ∉ children M w' := by
        intro h
        have hp := (mem_children_iff.mp h).2
        rw [hq] at hp
        exact hdq (Option.some.inj hp).symm
      rw [← topped_take_eq hlen hw'x hno]
      exact hUT.2
  obtain ⟨i, _, hui⟩ := (isUpg_take M (by omega) w').mp hUT.1
  obtain ⟨m, hm1, hm2, hcoli, hcase⟩ := upg_spec hui
  have heq : w' = i + 1 := by
    rcases hcase with heq | ⟨_, hlt⟩
    · exact heq
    · have hf := I.uat i w' hui (by omega)
      rw [htop'] at hf
      cases hf
  have hmr : m = r := by
    apply anc0_eq_of_e0 (anc0_of_par M 1 m w' hm2) (anc0_of_child hw')
    have h0 := congrArg Prod.fst hcoli
    have h0r := I.r0p w' r (mem_children_iff.mp hw').2
    change entry M 0 w' = entry M 0 m + 1 at h0
    omega
  subst m
  have he2' : entry M 2 w' = 1 := by
    have h2 := congrArg (fun c : Nat × Nat × Nat => c.2.2) hcoli
    change entry M 2 w' = entry M 2 r + 1 at h2
    omega
  refine ⟨htop', ?_, ?_, he2'⟩
  · rw [show w' - 1 = i by omega]; exact hui
  · rw [show w' - 1 = i by omega]; exact hm1

/-- **No child of `r` lies strictly between an untopped last counted child `c₀` and `q`.** -/
theorem no_mid_untop {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    {Lc : List Nat} {c0 : Nat} (hCL : CL (M.take (r + L)) r = Lc ++ [c0])
    (htop : topped (M.take (r + L)) c0 = false) :
    ∀ w ∈ children M r, ¬ (c0 < w ∧ w < q) := by
  intro w hw ⟨hc0w, hwq⟩
  obtain ⟨X, _⟩ := sInvXJ_std hM hS
  have hBL := X.loc.2.2.2
  have hBO := bumpOnly_std hM hS
  obtain ⟨hpq, _, _⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hqM : q ∈ children M r := mem_children_iff.mpr ⟨by omega, hpq⟩
  have hc0M : c0 ∈ children M r := by
    have hc0CL : c0 ∈ CL (M.take (r + L)) r := by rw [hCL]; simp
    have hc := cl_mem_children hc0CL
    rw [children_take] at hc
    exact (List.mem_filter.mp hc).1
  obtain ⟨b1, hb1, hc0b1, hb1w, hnb1⟩ := next_sib hc0M hw hc0w
  have hb1q : b1 < q := by omega
  obtain ⟨b2, hb2, hb1b2, hb2q, hnb2⟩ := next_sib hb1 hqM hb1q
  obtain ⟨htop1, -, -, he2b1⟩ := after_c0_facts hM hS I hlen hr hq hqr hncl hCL hb1 hc0b1 (by omega)
  obtain ⟨-, hup2, hp12, -⟩ := after_c0_facts hM hS I hlen hr hq hqr hncl hCL hb2 (by omega) hb2q
  have hcol01 : col M b1 = col M c0 :=
    decPColEqU_holds hM hS I hlen hr hq hqr hncl Lc c0 hCL c0 b1 hc0M hb1 le_rfl hc0b1 (by omega) hnb1
  -- the subtree of `b₁` ends at `b₂ − 1`
  have he : EndAt M b1 (b2 - 1) := endAt_sib hb1 hb2 hb1b2 hnb2
  have hAb : Anc0 M b1 (b2 - 1) := he.2.1 _ he.1 le_rfl
  have hrb1 : r < b1 := (mem_children hb1).1
  have hb2L : b2 < M.length := (mem_children hb2).2
  have he1eq : entry M 1 b1 = entry M 1 (b2 - 1) := by
    have hR1 := X.r1s b1 r (mem_children_iff.mp hb1).2
    have hlow := par1_entry_lt hp12
    have hbet := par1_between hp12 b1 hAb hrb1
    omega
  have he2b2m : entry M 2 (b2 - 1) ≠ 1 := upg_e2_ne hup2
  have hb1ne : b1 ≠ b2 - 1 := by
    intro h; rw [← h] at he2b2m; exact he2b2m he2b1
  obtain ⟨bb, hbbl⟩ : ∃ bb, (children M b1).getLast? = some bb := by
    cases hl : (children M b1).getLast? with
    | none =>
      exfalso
      have hnil : children M b1 = [] := List.getLast?_eq_none_iff.mp hl
      exact hb1ne (anc0_leaf hnil hAb).symm
    | some bb => exact ⟨bb, rfl⟩
  have hbbcol : col M bb = bump M b1 := by
    have h := htop1
    simp [topped, hbbl] at h
    exact h
  obtain ⟨hbbM, _⟩ := getLast_children hbbl
  have hbbAnc : Anc0 M bb (b2 - 1) := by
    apply anc0_last_child hbbl hAb ?_ (by omega)
    by_contra hlt
    have hAbb : Anc0 M b1 bb := anc0_of_child hbbM
    exact he.2.2 (anc_between hAbb (b2 - 1 + 1) (by omega) (by omega))
  have hbbe : entry M 0 bb = entry M 0 b1 + 1 ∧ entry M 1 bb = entry M 1 b1 ∧ entry M 2 bb = 1 := by
    have h := hbbcol
    rw [entry_col M bb] at h
    simp only [bump, Prod.mk.injEq] at h
    exact h
  have hbbne : bb ≠ b2 - 1 := by
    intro h
    have h2 := hbbe.2.2
    rw [h] at h2
    exact he2b2m h2
  obtain ⟨d, hdbb, hdA⟩ := child_toward hbbAnc hbbne (by omega)
  have hrd : r < d := by
    have := (mem_children hdbb).1; have := (mem_children hbbM).1; omega
  have he1d : entry M 1 (b2 - 1) ≤ entry M 1 d := par1_between hp12 d hdA hrd
  have hb1only : children M b1 = [bb] := hBO b1 bb d hbbM hbbcol hdbb (by omega)
  have hbb1 : b1 + 1 = bb := by
    have hf := first_child hbbM
    rw [hb1only] at hf
    simpa using hf
  have hf2 : bb + 1 ∈ children M bb := first_child hdbb
  have hcold : colLe (col M d) (col M (bb + 1)) := sib_colLe X.loc.1 hf2 hdbb (mem_children hdbb).1
  have h0f2 := X.r0p (bb + 1) bb (mem_children_iff.mp hf2).2
  have he1f2 : entry M 1 d ≤ entry M 1 (bb + 1) := by
    have h0d := X.r0p d bb (mem_children_iff.mp hdbb).2
    unfold colLe at hcold
    rw [entry_col M d, entry_col M (bb + 1)] at hcold
    simp only at hcold
    omega
  -- `c₀`: not topped in `M`, with the column of `b₁`
  have hc0x : c0 < r + L := by omega
  have htopc0 : topped M c0 = false := by
    have hno : r + L ∉ children M c0 := by
      intro h
      have hp := (mem_children_iff.mp h).2
      rw [hq] at hp
      have : q = c0 := Option.some.inj hp
      omega
    rw [← topped_take_eq hlen hc0x hno]; exact htop
  obtain ⟨l, hl⟩ : ∃ l, (children M c0).getLast? = some l := by
    cases hl : (children M c0).getLast? with
    | none =>
      exfalso
      simp [topped, hl] at htopc0
    | some l => exact ⟨l, rfl⟩
  have hf1 : c0 + 1 ∈ children M c0 := first_child (getLast_children hl).1
  have hc01 : entry M 0 c0 = entry M 0 b1 ∧ entry M 1 c0 = entry M 1 b1 ∧
      entry M 2 c0 = entry M 2 b1 := by
    have h := hcol01
    rw [entry_col M b1, entry_col M c0] at h
    simp only [Prod.mk.injEq] at h
    omega
  have h0f1 := X.r0p (c0 + 1) c0 (mem_children_iff.mp hf1).2
  have hz1 := X.loc.2.1 c0 (c0 + 1) (by omega) hf1
  have hz2 := X.z2 (c0 + 1)
  -- `S1` on `c₀`, `b₁`
  obtain ⟨l1, l2, hsplit⟩ := consec_split (children_sorted M r) hc0M hb1 hc0b1 hnb1
  have hseq := S1_std hM r l1 l2 c0 b1 hsplit
  have hsubb : ∃ Tb, subT M b1 = col M b1 :: col M bb :: col M (bb + 1) :: Tb := by
    unfold subT
    have hbbL : bb < M.length := (mem_children hbbM).2
    have hbb1L : bb + 1 < M.length := (mem_children hf2).2
    rw [hbb1, takeWhile_drop_cons hbbL (by omega), takeWhile_drop_cons hbb1L (by omega)]
    exact ⟨_, rfl⟩
  obtain ⟨Tb, hsubb⟩ := hsubb
  have hsubc : subT M c0 = col M c0 :: col M (c0 + 1) ::
      (M.drop (c0 + 1 + 1)).takeWhile (fun q => decide (entry M 0 c0 < q.1)) := by
    unfold subT
    rw [takeWhile_drop_cons (mem_children hf1).2 (by omega)]
  rw [hsubc, hsubb] at hseq
  have hs1 := (seqLtB_cons_false hseq).2 hcol01.symm
  have hcmp1 := colLtB_false (seqLtB_cons_false hs1).1
  rw [entry_col M bb, entry_col M (c0 + 1)] at hcmp1
  simp only at hcmp1
  have hcolf1 : col M (c0 + 1) = col M bb := by
    rw [entry_col M (c0 + 1), entry_col M bb]
    simp only [Prod.mk.injEq]
    omega
  have hbumpf1 : col M (c0 + 1) = bump M c0 := by
    rw [entry_col M (c0 + 1)]
    simp only [bump, Prod.mk.injEq]
    omega
  have hs2 := (seqLtB_cons_false hs1).2 hcolf1
  rcases hTc : (M.drop (c0 + 1 + 1)).takeWhile (fun q => decide (entry M 0 c0 < q.1)) with _ | ⟨t, Tc'⟩
  · rw [hTc, seqLtB_nil_cons] at hs2
    cases hs2
  · rw [hTc] at hs2
    obtain ⟨hL3, ht, _⟩ := takeWhile_drop_head hTc
    have hcmp2 := colLtB_false (seqLtB_cons_false hs2).1
    rw [ht, entry_col M (bb + 1), entry_col M (c0 + 1 + 1)] at hcmp2
    simp only at hcmp2
    have hgt : entry M 0 (c0 + 1) < entry M 0 (c0 + 1 + 1) := by omega
    have hp3 : par M 0 (c0 + 1 + 1) = some (c0 + 1) := par0_next hgt
    have hc3 : c0 + 1 + 1 ∈ children M (c0 + 1) := mem_children_iff.mpr ⟨hL3, hp3⟩
    have h03 := X.r0p (c0 + 1 + 1) (c0 + 1) hp3
    have he13 : entry M 1 c0 ≤ entry M 1 (c0 + 1 + 1) := by omega
    obtain ⟨_, _, _, hlast⟩ := hBL c0 (c0 + 1) (c0 + 1 + 1) hf1 hbumpf1 hc3 he13
    have htt : topped M c0 = true := by simp [topped, hlast, hbumpf1]
    rw [htopc0] at htt
    cases htt

/-- **`q − 1` lies below an untopped last counted child `c₀`** (`c₀` and `q` are adjacent children of `r`). -/
theorem anc_c0_qm1 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    {Lc : List Nat} {c0 : Nat} (hCL : CL (M.take (r + L)) r = Lc ++ [c0])
    (htop : topped (M.take (r + L)) c0 = false) :
    EndAt M c0 (q - 1) ∧ Anc0 M c0 (q - 1) := by
  obtain ⟨hpq, hnqT, _⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hqM : q ∈ children M r := mem_children_iff.mpr ⟨by omega, hpq⟩
  have hc0CL : c0 ∈ CL (M.take (r + L)) r := by rw [hCL]; simp
  have hc0M : c0 ∈ children M r := by
    have hc := cl_mem_children hc0CL
    rw [children_take] at hc
    exact (List.mem_filter.mp hc).1
  have hc0q : c0 < q := by
    have hle := child_r_le_q hM hS I hlen hr hq hqr hncl hc0M
    have hcnt : Counted (M.take (r + L)) r c0 := of_decide_eq_true (List.mem_filter.mp hc0CL).2
    have hne : c0 ≠ q := by
      intro h
      rw [h] at hcnt
      exact hnqT hcnt
    omega
  have he := endAt_sib hc0M hqM hc0q (no_mid_untop hM hS I hlen hr hq hqr hncl hCL htop)
  exact ⟨he, he.2.1 _ he.1 le_rfl⟩

end Ytosk.AC2

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

/-- **The leaf `c1-untop-path` without its first part**: every link of the path from an untopped `c₀` down to
`q − 1` that is not a bump link is a counted child. The first part (`q − 1` lies below `c₀`) is `anc_c0_qm1`. -/
def C1UntopLinks (M : Mat) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ Lc c0, CL (M.take (r + L)) r = Lc ++ [c0] → topped (M.take (r + L)) c0 = false →
      ∀ p a, Anc0 (M.take (r + L)) c0 p → a ∈ children (M.take (r + L)) p →
        Anc0 (M.take (r + L)) a (q - 1) → col (M.take (r + L)) a ≠ bump (M.take (r + L)) p →
        Counted (M.take (r + L)) p a

theorem c1UntopPath_of_links {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (h : C1UntopLinks M) : C1UntopPath M := by
  intro r L hlen hr q hq hqr hncl hun Lc c0 hCL htop
  have hqx : q < r + L := par_lt M 0 _ _ hq
  exact ⟨Ytosk.WfTerm.anc0_take
      (AC2.anc_c0_qm1 C.std C.ne (coreW C.S C.I) hlen hr hq hqr hncl hCL htop).2 (by omega),
    h r L hlen hr q hq hqr hncl hun Lc c0 hCL htop⟩

theorem hP_of_links (h : T2AtV3 (fun M _ => C1UntopLinks M)) : T2AtV3 (fun M _ => C1UntopPath M) :=
  fun M ρ rk C hz h2 => c1UntopPath_of_links C (h M ρ rk C hz h2)

end Ytosk.ACpF

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G ACpF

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
    (hPL : T2AtV3 (fun M _ => ACpF.C1UntopLinks M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR14 hInL hPL hLev hLast2 hCopy hKG3

theorem translation_order_res67
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res66 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR14 hInL
    (ACpF.hP_of_links hPL) hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res77
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res76 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR14 hInL
    (ACpF.hP_of_links hPL) hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.AC2.no_mid_untop
#print axioms Ytosk.AC2.anc_c0_qm1
#print axioms Ytosk.ACpF.c1UntopPath_of_links
#print axioms Ytosk.V3Main.SeedPF.translation_order_res67
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res77
