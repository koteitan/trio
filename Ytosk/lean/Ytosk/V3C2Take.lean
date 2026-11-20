import Ytosk.V3C2AccHi
import Ytosk.V3DecPShape
import Ytosk.V3DecPUntopA

/-!
**In case C2, `x − 1` does not upgrade to a child of `r`** (2026-11-20).

A step towards transferring `DecPShape2` (stated with `M.take x`) to case C2: the target `k` of `upg_M(x − 1)` is `x`
or an ancestor of `x − 1` (`upg_spec`); an ancestor of `x − 1` that is a child of `r` is `q`; and `q` is topped in `M`
(its last child `x` is its bump child, `c_q_facts`), so `UAT` excludes `k = q`. Measured first on 27,224 C2 matrices
(`probe_take.py`).
-/

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G V3Main V3Main.SeedPF AQS

theorem upg_last_not_child_r {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) {r L q k : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hu : upg M (r + L - 1) = some k) : k ∉ children M r := by
  obtain ⟨hpq, _, hxb⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  intro hk
  obtain ⟨m, _, _, _, hk'⟩ := upg_spec hu
  rcases hk' with hk' | ⟨hA, hlt⟩
  · have hkx : k = r + L := by omega
    subst hkx
    have hp := (mem_children_iff.mp hk).2
    rw [hq] at hp
    exact hqr (Option.some.inj hp)
  · have hAqx : Anc0 M q (r + L) := anc0_of_par M 0 q (r + L) hq
    have hAq : Anc0 M q (r + L - 1) := anc_between hAqx (r + L - 1) (by omega) (by omega)
    have hqr' : q ∈ children M r := mem_children_iff.mpr ⟨by omega, hpq⟩
    have hkq : k = q := by
      rcases le_total k q with h | h
      · have hkq := anc0_linear hA hAq h
        by_contra hne
        have hkr := anc0_par hkq hne hpq
        have h1 := hkr.le
        have h2 := (mem_children hk).1
        omega
      · have hqk := anc0_linear hAq hA h
        by_contra hne
        have hkp := (mem_children_iff.mp hk).2
        have hqr2 := anc0_par hqk (Ne.symm hne) hkp
        have h1 := hqr2.le
        have h2 := (mem_children hqr').1
        omega
    subst hkq
    have hxq : r + L ∈ children M k := mem_children_iff.mpr ⟨by omega, hq⟩
    have hcqM : children M k = (children M k).filter (fun d => decide (d < r + L)) ++ [r + L] :=
      split_last_max _ _ (children_sorted M _) hxq (fun d hd => by have := (mem_children hd).2; omega)
    have htop : topped M k = true := by
      unfold topped; rw [hcqM, List.getLast?_append]; simp [hxb]
    have hfalse := I.uat (r + L - 1) k hu (by omega)
    rw [htop] at hfalse
    cases hfalse

/-- Every child of `r` is at most `q` (`x` lies below `q` and is the last column). -/
theorem child_r_le_q {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    {c : Nat} (hc : c ∈ children M r) : c ≤ q := by
  obtain ⟨hpq, _, _⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hqx : q < r + L := par_lt M 0 _ _ hq
  by_contra hlt
  have hcM := (mem_children hc).2
  have hAqx : Anc0 M q (r + L) := anc0_of_par M 0 q (r + L) hq
  have hcx : c ≤ r + L := by omega
  have hAqc : Anc0 M q c := anc_between hAqx c (by omega) hcx
  have hcq : c ≠ q := by omega
  have hqr2 := anc0_par hAqc (Ne.symm hcq) (mem_children_iff.mp hc).2
  have h1 := hqr2.le
  have h2 := (mem_children (mem_children_iff.mpr ⟨by omega, hpq⟩)).1
  omega

/-- **`CL_T(r) = CL_M(r)` in case C2**, `T = M.take x`. -/
theorem cl_take_r {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) {r L q k : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hu : upg M (r + L - 1) = some k) : CL (M.take (r + L)) r = CL M r := by
  obtain ⟨hpq, hnT, _⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hchT : children (M.take (r + L)) r = children M r := by
    rw [children_take, List.filter_eq_self]
    intro c hc
    simp only [decide_eq_true_eq]
    have h1 := child_r_le_q hM hS I hlen hr hq hqr hncl hc
    omega
  have hnM : ¬ Counted M r q := by
    intro hcq
    apply hncl
    have hqCL : q ∈ CL M r := by
      unfold CL
      exact List.mem_filter.mpr ⟨mem_children_iff.mpr ⟨by omega, hpq⟩, by simpa using hcq⟩
    refine ⟨(CL M r).filter (fun d => decide (d < q)), ?_⟩
    exact split_last_max _ _ ((children_sorted M r).filter _) hqCL
      (fun d hd => child_r_le_q hM hS I hlen hr hq hqr hncl (cl_mem_children hd))
  unfold CL
  rw [hchT]
  apply List.filter_congr
  intro c hc
  have hcq : c ≤ q := child_r_le_q hM hS I hlen hr hq hqr hncl hc
  have hcx : c < r + L := by omega
  by_cases hcq' : c = q
  · subst hcq'
    simp only [decide_eq_false hnT, decide_eq_false hnM]
  · have hcol : col (M.take (r + L)) c = col M c := col_take M hcx
    have hbump : bump (M.take (r + L)) r = bump M r := bump_take M hrx
    have hxc : r + L ∉ children M c := by
      intro h
      have hp := (mem_children_iff.mp h).2
      rw [hq] at hp
      exact hcq' (Option.some.inj hp).symm
    have htop : topped (M.take (r + L)) c = topped M c := topped_take_eq (by omega) hcx hxc
    have hup : isUpg (M.take (r + L)) c = isUpg M c := by
      apply Bool.eq_iff_iff.mpr
      rw [isUpg_take M (by omega) c]
      unfold isUpg
      rw [List.any_eq_true]
      constructor
      · rintro ⟨j, hj, hjc⟩
        exact ⟨j, List.mem_range.mpr (by omega), by simp [hjc]⟩
      · rintro ⟨j, hj, hjc⟩
        have hjM := List.mem_range.mp hj
        have hjc' : upg M j = some c := by simpa using hjc
        refine ⟨j, ?_, hjc'⟩
        by_contra hge
        rcases (show j = r + L - 1 ∨ j = r + L by omega) with hj1 | hj1
        · subst hj1
          rw [hu] at hjc'
          cases hjc'
          exact upg_last_not_child_r hM hS I hlen hr hq hqr hncl hu hc
        · subst hj1
          have hnone : upg M (r + L) = none := by
            unfold upg
            rw [if_pos (Or.inr (Or.inr (by omega)))]
          rw [hnone] at hjc'
          cases hjc'
    have hiff : Counted (M.take (r + L)) r c ↔ Counted M r c := by
      unfold Counted
      rw [hcol, hbump, htop, hup]
    exact decide_eq_decide.mpr hiff

/-- **`DecPShape2` in case C2, read in `M`**: for a topped `c₀`, each pair of adjacent children `w < w′` of `r` up to `q`
has a bump child `b` of `w` with `w′ − 1` a child of `b` that upgrades to `w′`. -/
theorem decPShape2_C2 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) {r L q k : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hu : upg M (r + L - 1) = some k) {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0])
    (htop : topped M c0 = true) :
    ∀ w w', w ∈ children M r → w' ∈ children M r → c0 ≤ w → w < w' → w' ≤ q →
      (∀ c ∈ children M r, ¬ (w < c ∧ c < w')) →
      ∃ b, b ∈ children M w ∧ b < r + L ∧ col M b = bump M w ∧ w' - 1 ∈ children M b ∧
        upg M (w' - 1) = some w' := by
  have hsh := V3Main.SeedPF.decPShape2_of_colEq hM hS I hlen hr hq hqr hncl
    (fun Lc c0 hCL _ => V3Main.SeedPF.decPColEqU_holds hM hS I hlen hr hq hqr hncl Lc c0 hCL)
  have hCLT : CL (M.take (r + L)) r = pre ++ [c0] := by
    rw [cl_take_r hM hS I hlen hr hq hqr hncl hu]; exact hCL
  have hc0 : c0 ∈ CL M r := by rw [hCL]; simp
  have hc0r := cl_mem_children hc0
  have hc0q : c0 ≠ q := fun h => hncl ⟨pre, by rw [← h]; exact hCL⟩
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hc0x : c0 < r + L := by
    have := child_r_le_q hM hS I hlen hr hq hqr hncl hc0r
    omega
  have hxc : r + L ∉ children M c0 := by
    intro h
    have hp := (mem_children_iff.mp h).2
    rw [hq] at hp
    exact hc0q (Option.some.inj hp).symm
  have htopT : topped (M.take (r + L)) c0 = true := by
    rw [topped_take_eq (by omega) hc0x hxc]; exact htop
  exact hsh pre c0 hCLT htopT

theorem upg_e1_ne {M : Mat} {n k : Nat} (h : upg M n = some k) : entry M 1 n ≠ 0 := by
  intro he
  unfold upg at h
  rw [if_pos (Or.inl he)] at h
  cases h

/-- **The rows of a block** in the topped case: row 2 of `w` is `1` (it has a bump child) and row 1 is nonzero (the
column of `w` is the column of `w′`, the target of an upgrade). -/
theorem sib_rows_C2 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) {r L q k : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hu : upg M (r + L - 1) = some k) {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0])
    (htop : topped M c0 = true) {w w' : Nat} (hw : w ∈ children M r) (hw' : w' ∈ children M r)
    (hc0w : c0 ≤ w) (hww' : w < w') (hw'q : w' ≤ q) (hnb : ∀ c ∈ children M r, ¬ (w < c ∧ c < w')) :
    entry M 2 w = 1 ∧ entry M 1 w ≠ 0 := by
  obtain ⟨b, hb, _, hbcol, _, hup⟩ :=
    decPShape2_C2 hM hS I hlen hr hq hqr hncl hu hCL htop w w' hw hw' hc0w hww' hw'q hnb
  refine ⟨I.be w b hb hbcol, ?_⟩
  have hCLT : CL (M.take (r + L)) r = pre ++ [c0] := by
    rw [cl_take_r hM hS I hlen hr hq hqr hncl hu]; exact hCL
  have hcolEq : col M w' = col M w :=
    V3Main.SeedPF.decPColEqU_holds hM hS I hlen hr hq hqr hncl pre c0 hCLT w w' hw hw' hc0w hww' hw'q hnb
  obtain ⟨m, _, _, hcolw', _⟩ := upg_spec hup
  have h1 : entry M 1 w' = entry M 1 (w' - 1) := e1_of_col hcolw'
  have h2 : entry M 1 w' = entry M 1 w := by
    show (col M w').2.1 = (col M w).2.1
    rw [hcolEq]
  have h3 := upg_e1_ne hup
  omega

/-- The children of `r` from `c₀` to `q` have the column of `q` (adjacent ones are equal, `decPColEqU_holds`). -/
theorem col_eq_q_C2 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0]) :
    ∀ d w, q - w ≤ d → w ∈ children M r → c0 ≤ w → w ≤ q → col M w = col M q := by
  obtain ⟨hpq, _, _⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hqM : q ∈ children M r := mem_children_iff.mpr ⟨by have := par_lt M 0 _ _ hq; omega, hpq⟩
  have hCLT : CL (M.take (r + L)) r = pre ++ [c0] := by
    rw [← cl_C_any hM hS I hlen hr hq hqr hncl]; exact hCL
  intro d
  induction d with
  | zero =>
    intro w hd _ _ hwq
    have : w = q := by omega
    rw [this]
  | succ d ih =>
    intro w hd hw hc0w hwq
    by_cases hwq' : w = q
    · rw [hwq']
    · have hne : (children M r).filter (fun c => decide (w < c)) ≠ [] := by
        intro h
        have : q ∈ (children M r).filter (fun c => decide (w < c)) :=
          List.mem_filter.mpr ⟨hqM, by simp; omega⟩
        rw [h] at this
        simp at this
      obtain ⟨w', hw'f, hmin⟩ := V3Main.SeedPF.exists_min_mem hne
      have hw' := (List.mem_filter.mp hw'f).1
      have hww' : w < w' := by simpa using (List.mem_filter.mp hw'f).2
      have hw'q : w' ≤ q := hmin q (List.mem_filter.mpr ⟨hqM, by simp; omega⟩)
      have hnb : ∀ c ∈ children M r, ¬ (w < c ∧ c < w') := by
        intro c hc ⟨h1, h2⟩
        have := hmin c (List.mem_filter.mpr ⟨hc, by simpa using h1⟩)
        omega
      have hcol := V3Main.SeedPF.decPColEqU_holds hM hS I hlen hr hq hqr hncl pre c0 hCLT w w' hw hw'
        hc0w hww' hw'q hnb
      rw [← hcol]
      exact ih w' (by omega) hw' (by omega) hw'q

/-- **`P_1(w) = r`** for the children of `r` from `c₀` to `q`. -/
theorem par1_r_C2 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0]) {w : Nat} (hw : w ∈ children M r)
    (hc0w : c0 ≤ w) (hwq : w ≤ q) : par M 1 w = some r := by
  obtain ⟨_, _, hxb⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hcol := col_eq_q_C2 hM hS I hlen hr hq hqr hncl hCL (q - w) w le_rfl hw hc0w hwq
  have he1q : entry M 1 r < entry M 1 q := by
    have hp1x := par1_x_r (show r + L < M.length by omega) I.z2 I.z1 hr
    have hlt := par1_entry_lt hp1x
    have he := congrArg (fun c : Nat × Nat × Nat => c.2.1) hxb
    change entry M 1 (r + L) = entry M 1 q at he
    omega
  have he1w : entry M 1 w = entry M 1 q := by
    show (col M w).2.1 = (col M q).2.1
    rw [hcol]
  exact par1_of_child (mem_children_iff.mp hw).2 (by omega)

/-- **The bump child of a block has a single child** (`SibDec` and `BumpLeaf`). -/
theorem block_kid_single {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0]) {w w' b : Nat} (hw : w ∈ children M r)
    (hw' : w' ∈ children M r) (hc0w : c0 ≤ w) (hww' : w < w') (hw'q : w' ≤ q)
    (hb : b ∈ children M w) (hbcol : col M b = bump M w) (hk : w' - 1 ∈ children M b)
    (hup : upg M (w' - 1) = some w') : children M b = [w' - 1] := by
  have hBL : BumpLeaf M := (sInvXJ_std hM hS).1.loc.2.2.2
  have hcw := col_eq_q_C2 hM hS I hlen hr hq hqr hncl hCL (q - w) w le_rfl hw hc0w (by omega)
  have hcw' := col_eq_q_C2 hM hS I hlen hr hq hqr hncl hCL (q - w') w' le_rfl hw' (by omega) hw'q
  obtain ⟨m, _, _, hcolw', _⟩ := upg_spec hup
  have he1k : entry M 1 (w' - 1) = entry M 1 w := by
    have h1 : entry M 1 w' = entry M 1 (w' - 1) := e1_of_col hcolw'
    have h2 : entry M 1 w' = entry M 1 w := by
      show (col M w').2.1 = (col M w).2.1
      rw [hcw', hcw]
    omega
  obtain ⟨_, _, hlastb, _⟩ := hBL w b (w' - 1) hb hbcol hk (by omega)
  have hall : ∀ c ∈ children M b, c = w' - 1 := by
    intro c hc
    have hle := (getLast_children hlastb).2 c hc
    by_contra hne
    have hlt : c < w' - 1 := lt_of_le_of_ne hle hne
    have hcl := sib_le_lt I.sd hc hk hlt
    have he1c : entry M 1 c < entry M 1 w := by
      by_contra hge
      obtain ⟨_, _, hlast2, _⟩ := hBL w b c hb hbcol hc (by omega)
      rw [hlastb] at hlast2
      exact hne (Option.some.inj hlast2).symm
    have h0c := I.r0p c b (mem_children_iff.mp hc).2
    have h0k := I.r0p (w' - 1) b (mem_children_iff.mp hk).2
    unfold colLe at hcl
    have e0k : (col M (w' - 1)).1 = entry M 0 (w' - 1) := rfl
    have e0c : (col M c).1 = entry M 0 c := rfl
    have e1k : (col M (w' - 1)).2.1 = entry M 1 (w' - 1) := rfl
    have e1c : (col M c).2.1 = entry M 1 c := rfl
    rw [e0k, e0c, e1k, e1c] at hcl
    omega
  have hsorted := children_sorted M b
  generalize hl : children M b = l at hall hsorted hk
  match l, hall, hsorted, hk with
  | [], _, _, hk => simp at hk
  | [x], hall, _, _ => rw [hall x (by simp)]
  | x :: y :: t, hall, hsorted, _ =>
    have hx := hall x (by simp)
    have hy := hall y (by simp)
    have hxy := (List.pairwise_cons.mp hsorted).1 y (by simp)
    omega

/-- The narrow fact left for the topped case: in each block the bump child and its child are the only children. -/
def SibSingle (M : Mat) (r c0 q : Nat) : Prop :=
  ∀ w w', w ∈ children M r → w' ∈ children M r → c0 ≤ w → w < w' → w' ≤ q →
    (∀ c ∈ children M r, ¬ (w < c ∧ c < w')) →
    ∀ b, b ∈ children M w → col M b = bump M w → w' - 1 ∈ children M b →
      children M w = [b] ∧ children M b = [w' - 1]

/-- **`SibChain` from `SibSingle`** in the topped case. -/
theorem sibChain_of_single {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) {r L q k : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hu : upg M (r + L - 1) = some k) {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0])
    (htop : topped M c0 = true) (hs : SibSingle M r c0 q) : SibChain M r c0 q := by
  obtain ⟨hpq, _, _⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hqM : q ∈ children M r := mem_children_iff.mpr ⟨by have := par_lt M 0 _ _ hq; omega, hpq⟩
  have hc0 : c0 ∈ CL M r := by rw [hCL]; simp
  have hc0r := cl_mem_children hc0
  have hc0q : c0 ≠ q := fun h => hncl ⟨pre, by rw [← h]; exact hCL⟩
  have hc0le : c0 ≤ q := child_r_le_q hM hS I hlen hr hq hqr hncl hc0r
  have key : ∀ d w, q - w ≤ d → w ∈ children M r → c0 ≤ w → w ≤ q →
      ∃ m, q = w + 3 * m ∧ ∀ i, i < m → SibBlock M r (w + 3 * i) := by
    intro d
    induction d with
    | zero =>
      intro w hd _ _ hwq
      exact ⟨0, by omega, fun i hi => absurd hi (by omega)⟩
    | succ d ih =>
      intro w hd hw hc0w hwq
      by_cases hwq' : w = q
      · exact ⟨0, by omega, fun i hi => absurd hi (by omega)⟩
      · have hne : (children M r).filter (fun c => decide (w < c)) ≠ [] := by
          intro h
          have : q ∈ (children M r).filter (fun c => decide (w < c)) :=
            List.mem_filter.mpr ⟨hqM, by simp; omega⟩
          rw [h] at this
          simp at this
        obtain ⟨w', hw'f, hmin⟩ := V3Main.SeedPF.exists_min_mem hne
        have hw' := (List.mem_filter.mp hw'f).1
        have hww' : w < w' := by simpa using (List.mem_filter.mp hw'f).2
        have hw'q : w' ≤ q := hmin q (List.mem_filter.mpr ⟨hqM, by simp; omega⟩)
        have hnb : ∀ c ∈ children M r, ¬ (w < c ∧ c < w') := by
          intro c hc ⟨h1, h2⟩
          have := hmin c (List.mem_filter.mpr ⟨hc, by simpa using h1⟩)
          omega
        obtain ⟨b, hb, _, hbcol, hk', hup⟩ :=
          decPShape2_C2 hM hS I hlen hr hq hqr hncl hu hCL htop w w' hw hw' hc0w hww' hw'q hnb
        obtain ⟨hchw, hchb⟩ := hs w w' hw hw' hc0w hww' hw'q hnb b hb hbcol hk'
        have hb1 : b = w + 1 := by
          have h := first_child hb
          rw [hchw] at h
          simp at h
          omega
        have hk1 : w' - 1 = b + 1 := by
          have h := first_child hk'
          rw [hchb] at h
          simp at h
          omega
        have hw3 : w' = w + 3 := by omega
        obtain ⟨hr2, hr1⟩ := sib_rows_C2 hM hS I hlen hr hq hqr hncl hu hCL htop hw hw' hc0w hww' hw'q hnb
        have hp1 := par1_r_C2 hM hS I hlen hr hq hqr hncl hCL hw hc0w (by omega)
        have hblock : SibBlock M r w := by
          refine ⟨?_, ?_, ?_, ?_, hp1, hr1, by omega⟩
          · rw [hchw, hb1]
          · rw [← hb1]; exact hbcol
          · rw [← hb1, hchb]; congr 1; omega
          · have h := hup
            rw [show w' - 1 = w + 2 by omega, hw3] at h
            exact h
        obtain ⟨m, hqm, hbl⟩ := ih w' (by omega) hw' (by omega) hw'q
        refine ⟨m + 1, by omega, ?_⟩
        intro i hi
        rcases i with _ | i
        · simpa using hblock
        · have h := hbl i (by omega)
          rwa [show w' + 3 * i = w + 3 * (i + 1) by omega] at h
  obtain ⟨m, hqm, hbl⟩ := key (q - c0) c0 le_rfl hc0r le_rfl hc0le
  exact ⟨m, by omega, hqm, hbl⟩

/-- The leaf: for a topped `c₀` only the single children of the blocks (`SibSingle`), or the other case of
`C2ChainPathR11`. -/
def C2ChainPathR12 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  (∃ pre c0, CL M r = pre ++ [c0] ∧ topped M c0 = true ∧ SibSingle M r c0 q) ∨
  (∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∃ pre c0, CL M r = pre ++ [c0] ∧ c0 ≠ q - 1 ∧
      (ChainPathC9 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 ∨ BumpOne M c0 q) ∧
      RootHiSame M ρ pre c0)

theorem hC2PathR11_of_R12 (h : T2AtV3 (fun M ρ => C2At C2ChainPathR12 M ρ)) :
    T2AtV3 (fun M ρ => C2At C2ChainPathR11 M ρ) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu
  rcases h M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu with ⟨pre, c0, hCL, htop, hs⟩ | h11
  · have I := coreW C.S C.I
    exact Or.inl ⟨pre, c0, hCL, sibChain_of_single C.std C.ne I hlen hr hq hqr hncl hu hCL htop hs⟩
  · exact Or.inr h11

/-- The narrower fact: in each block the bump child is the only child (`children(b)` is then proved). -/
def SibSingleW (M : Mat) (r c0 q : Nat) : Prop :=
  ∀ w w', w ∈ children M r → w' ∈ children M r → c0 ≤ w → w < w' → w' ≤ q →
    (∀ c ∈ children M r, ¬ (w < c ∧ c < w')) →
    ∀ b, b ∈ children M w → col M b = bump M w → w' - 1 ∈ children M b → children M w = [b]

theorem sibSingle_of_W {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) {r L q k : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hu : upg M (r + L - 1) = some k) {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0])
    (htop : topped M c0 = true) (hW : SibSingleW M r c0 q) : SibSingle M r c0 q := by
  intro w w' hw hw' hc0w hww' hw'q hnb b hb hbcol hk
  refine ⟨hW w w' hw hw' hc0w hww' hw'q hnb b hb hbcol hk, ?_⟩
  obtain ⟨b', hb', _, hb'col, hk', hup⟩ :=
    decPShape2_C2 hM hS I hlen hr hq hqr hncl hu hCL htop w w' hw hw' hc0w hww' hw'q hnb
  exact block_kid_single hM hS I hlen hr hq hqr hncl hCL hw hw' hc0w hww' hw'q hb hbcol hk hup

/-- The leaf with `SibSingleW` in place of `SibSingle`. -/
def C2ChainPathR13 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  (∃ pre c0, CL M r = pre ++ [c0] ∧ topped M c0 = true ∧ SibSingleW M r c0 q) ∨
  (∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∃ pre c0, CL M r = pre ++ [c0] ∧ c0 ≠ q - 1 ∧
      (ChainPathC9 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 ∨ BumpOne M c0 q) ∧
      RootHiSame M ρ pre c0)

theorem hC2PathR12_of_R13 (h : T2AtV3 (fun M ρ => C2At C2ChainPathR13 M ρ)) :
    T2AtV3 (fun M ρ => C2At C2ChainPathR12 M ρ) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu
  rcases h M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu with ⟨pre, c0, hCL, htop, hW⟩ | h11
  · have I := coreW C.S C.I
    exact Or.inl ⟨pre, c0, hCL, htop, sibSingle_of_W C.std C.ne I hlen hr hq hqr hncl hu hCL htop hW⟩
  · exact Or.inr h11

/-- **A structural fact of standard matrices** (measured: 245,493 cases, 0 exceptions, `probe_bumponly.py`): a bump
child whose subtree reaches the row 1 of its parent is the only child (`BumpLeaf` gives: the last child). -/
def BumpOnly (M : Mat) : Prop :=
  ∀ w b c, b ∈ children M w → col M b = bump M w → c ∈ children M b → entry M 1 w ≤ entry M 1 c →
    children M w = [b]

theorem sibSingleW_of_bumpOnly {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) {r L q k : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hu : upg M (r + L - 1) = some k) {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0])
    (htop : topped M c0 = true) (hBO : BumpOnly M) : SibSingleW M r c0 q := by
  intro w w' hw hw' hc0w hww' hw'q hnb b hb hbcol hk
  obtain ⟨_, _, _, _, _, hup⟩ :=
    decPShape2_C2 hM hS I hlen hr hq hqr hncl hu hCL htop w w' hw hw' hc0w hww' hw'q hnb
  have hcw := col_eq_q_C2 hM hS I hlen hr hq hqr hncl hCL (q - w) w le_rfl hw hc0w (by omega)
  have hcw' := col_eq_q_C2 hM hS I hlen hr hq hqr hncl hCL (q - w') w' le_rfl hw' (by omega) hw'q
  obtain ⟨m, _, _, hcolw', _⟩ := upg_spec hup
  have h1 : entry M 1 w' = entry M 1 (w' - 1) := e1_of_col hcolw'
  have h2 : entry M 1 w' = entry M 1 w := by
    show (col M w').2.1 = (col M w).2.1
    rw [hcw', hcw]
  exact hBO w b (w' - 1) hb hbcol hk (by omega)

/-- The leaf with `BumpOnly` as a separate structural hypothesis: in the topped case nothing more is asked. -/
def C2ChainPathR14 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  (∃ pre c0, CL M r = pre ++ [c0] ∧ topped M c0 = true) ∨
  (∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∃ pre c0, CL M r = pre ++ [c0] ∧ c0 ≠ q - 1 ∧
      (ChainPathC9 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 ∨ BumpOne M c0 q) ∧
      RootHiSame M ρ pre c0)

theorem hC2PathR13_of_R14 (hBO : T2AtV3 (fun M _ => BumpOnly M))
    (h : T2AtV3 (fun M ρ => C2At C2ChainPathR14 M ρ)) :
    T2AtV3 (fun M ρ => C2At C2ChainPathR13 M ρ) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu
  rcases h M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu with ⟨pre, c0, hCL, htop⟩ | h11
  · have I := coreW C.S C.I
    exact Or.inl ⟨pre, c0, hCL, htop,
      sibSingleW_of_bumpOnly C.std C.ne I hlen hr hq hqr hncl hu hCL htop (hBO M ρ rk C hz h2)⟩
  · exact Or.inr h11

end Ytosk.AC2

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
    (hC2PathR12 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR12 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hP : T2AtV3 (fun M _ => ACpF.C1UntopPath M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR12 hInL hP hLev hLast2 hCopy hKG3

theorem translation_order_res63
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res62 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hC2PathR11_of_R12 hC2PathR12) hInL hP hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res73
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res72 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hC2PathR11_of_R12 hC2PathR12) hInL hP hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hC2PathR13 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR13 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hP : T2AtV3 (fun M _ => ACpF.C1UntopPath M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR13 hInL hP hLev hLast2 hCopy hKG3

theorem translation_order_res64
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res63 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hC2PathR12_of_R13 hC2PathR13) hInL hP hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res74
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res73 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hC2PathR12_of_R13 hC2PathR13) hInL hP hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hBO : T2AtV3 (fun M _ => AC2.BumpOnly M))
    (hC2PathR14 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR14 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hP : T2AtV3 (fun M _ => ACpF.C1UntopPath M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hBO hC2PathR14 hInL hP hLev hLast2 hCopy hKG3

theorem translation_order_res65
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res64 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hC2PathR13_of_R14 hBO hC2PathR14) hInL hP hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res75
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res74 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hC2PathR13_of_R14 hBO hC2PathR14) hInL hP hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.AC2.sibSingleW_of_bumpOnly
#print axioms Ytosk.AC2.hC2PathR13_of_R14
#print axioms Ytosk.V3Main.SeedPF.translation_order_res65
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res75
#print axioms Ytosk.AC2.sibSingle_of_W
#print axioms Ytosk.AC2.hC2PathR12_of_R13
#print axioms Ytosk.V3Main.SeedPF.translation_order_res64
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res74
#print axioms Ytosk.AC2.block_kid_single
#print axioms Ytosk.AC2.hC2PathR11_of_R12
#print axioms Ytosk.V3Main.SeedPF.translation_order_res63
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res73
#print axioms Ytosk.AC2.sibChain_of_single
#print axioms Ytosk.AC2.col_eq_q_C2
#print axioms Ytosk.AC2.par1_r_C2
#print axioms Ytosk.AC2.sib_rows_C2
#print axioms Ytosk.AC2.decPShape2_C2
#print axioms Ytosk.AC2.upg_last_not_child_r
#print axioms Ytosk.AC2.child_r_le_q
#print axioms Ytosk.AC2.cl_take_r
