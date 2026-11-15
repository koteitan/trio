/-
**C2Kids6, field 1 in the upgrade case (agent QS, 2026-11-15).**

Field 1 of `T2C2Kids6`: in the case C2, if `c₀ − 1` upgrades to the last counted child `c₀` of `r`, the counted
children of `r` before `c₀` keep their `o` in `N = M[n]`.

`c₀` is an upgrade target and it is counted, so it is not topped: it has a last child `s₁`, and `s₁` is not its bump
child. `c₀` has row 2 equal to `1`, so no child of `c₀` is the target of an upgrade from the column before it.
Hence the closure of the changed calls (`DepS M (SC2 M q r)`) stays in

  the subtree of `q`  ∪  the calls of rank `≥ rk (o, r)`  ∪  the columns `≥ s₁`  ∪  `{(o, c₀)}`,

and `(o, d)` for a counted child `d < c₀` of `r` is in none of the four. This removes field 1 from the residual:
`C2Kids6` follows from its field 2 alone (`C2Kids7`).
-/
import Ytosk.V3C2Kids6

namespace Ytosk.AQS
open T Classical Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfAbsW Ytosk.WfT2X

/-- A parent that crosses the boundary at `s₁` (the last child of `c₀`) is `c₀` itself (with the child `s₁`) or `r`. -/
theorem parent_boundary_s1 {M : Mat} {r c0 s1 : Nat}
    (hpc0 : par M 0 c0 = some r) (hs1 : s1 ∈ children M c0)
    (hlast : ∀ c ∈ children M c0, c ≤ s1)
    (hsub : ∀ i, r < i → i < M.length → Anc0 M r i)
    {p c : Nat} (hc : c ∈ children M p) (hs : s1 ≤ c) :
    s1 ≤ p ∨ (p = c0 ∧ c = s1) ∨ p = r := by
  by_cases hp : s1 ≤ p
  · exact Or.inl hp
  have hrc0 := par_lt M 0 c0 r hpc0
  have hc0s1 := (mem_children hs1).1
  have hps1 := (mem_children_iff.mp hs1).2
  have hpc := (mem_children_iff.mp hc).2
  have hAps1 : Anc0 M p s1 := anc_between (anc0_of_child hc) s1 (by omega) hs
  have hApc0 : Anc0 M p c0 := anc0_par hAps1 (by omega) hps1
  by_cases hpc0' : p = c0
  · subst hpc0'
    exact Or.inr (Or.inl ⟨rfl, by have := hlast c hc; omega⟩)
  · have hApr : Anc0 M p r := anc0_par hApc0 hpc0' hpc0
    have hArc := hsub c (by omega) (mem_children hc).2
    have hArp := anc0_par hArc (by omega) hpc
    exact Or.inr (Or.inr (by have := hApr.le; have := hArp.le; omega))

/-- The C2 dependency closure when `c₀` is not topped: it does not enter the columns before the last child `s₁`
of `c₀`, except for `(o, c₀)`. No hypothesis on `upg M (c₀ − 1)`. -/
theorem depS_C2_untopped {M : Mat} {rk : Bool → Nat → Nat} (hR : Rk M rk) {q r c0 s1 : Nat}
    (hpq : par M 0 q = some r) (hqb : col M q ≠ bump M r) (he2r : entry M 2 r = 0)
    (hpc0 : par M 0 c0 = some r) (hc0b : col M c0 ≠ bump M r) (hc0q : c0 < q)
    (hsub : ∀ i, r < i → i < M.length → Anc0 M r i)
    (hs1 : s1 ∈ children M c0) (hlast : ∀ c ∈ children M c0, c ≤ s1)
    (hs1b : col M s1 ≠ bump M c0) (hs1u : upg M (s1 - 1) ≠ some s1) :
    ∀ {b i}, DepS M (SC2 M q r) b i → i < M.length →
      Anc0 M q i ∨ rk true r ≤ rk b i ∨ s1 ≤ i ∨ (b = true ∧ i = c0) := by
  have hrc0 := par_lt M 0 c0 r hpc0
  have hc0s1 := (mem_children hs1).1
  have hps1 := (mem_children_iff.mp hs1).2
  -- `s₁` is before `q`
  have hs1q : s1 < q := by
    by_contra hge
    have hA : Anc0 M c0 q := anc_between (anc0_of_child hs1) q (by omega) (by omega)
    have := (anc0_par hA (by omega) hpq).le
    omega
  intro b i h
  induction h with
  | @seed b i hs =>
    intro _
    rcases hs with hA | ⟨rfl, rfl⟩
    · exact Or.inl hA
    · exact Or.inr (Or.inl (le_refl _))
  | @ochild i c hc hcb hcu _ ih =>
    intro hi
    have hrk := (hR _ hi).2.1 _ hc hcb hcu
    have hpc := (mem_children_iff.mp hc).2
    rcases ih (mem_children hc).2 with hA | hle | hbig | ⟨_, hcc0⟩
    · by_cases hcq : c = q
      · subst c
        have hir : i = r := by rw [hpc] at hpq; exact Option.some.inj hpq
        subst i
        exact Or.inr (Or.inl (le_refl _))
      · exact Or.inl (anc0_par hA (Ne.symm hcq) hpc)
    · exact Or.inr (Or.inl (by omega))
    · rcases parent_boundary_s1 hpc0 hs1 hlast hsub hc hbig with hbig' | ⟨rfl, _⟩ | rfl
      · exact Or.inr (Or.inr (Or.inl hbig'))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inl (le_refl _))
    · subst hcc0
      have hir : i = r := by rw [hpc] at hpc0; exact Option.some.inj hpc0
      subst i
      exact Or.inr (Or.inl (le_refl _))
  | @ov i _ ih =>
    intro hi
    have := (hR _ hi).1
    rcases ih hi with hA | hle | hbig | ⟨hf, _⟩
    · exact Or.inl hA
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl hbig))
    · cases hf
  | @vpar i m h1 hm _ ih =>
    intro hi
    have hmi := par_lt M 1 i m hm
    have hrk := ((hR _ hi).2.2 h1).1 _ hm
    rcases ih (by omega) with hA | hle | hbig | ⟨hf, _⟩
    · exact Or.inl (Anc0.trans hA (anc0_of_par M 1 m i hm))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · cases hf
  | @vupg i k h1 h2 hk _ ih =>
    intro hi
    have hrk := ((hR _ hi).2.2 h1).2.1 h2 _ hk
    obtain ⟨_, _, _, _, hcase⟩ := upg_spec hk
    rcases ih (upg_lt hi hk) with hA | hle | hbig | ⟨hf, _⟩
    · rcases hcase with hk1 | ⟨hAk, _⟩
      · by_cases hkq : k = q
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · have hqk := hA.le
          exact Or.inl (anc_between hA i (by omega) (by omega))
      · exact Or.inl (Anc0.trans hA hAk)
    · exact Or.inr (Or.inl (by omega))
    · rcases hcase with hk1 | ⟨hAk, _⟩
      · by_cases hci : s1 ≤ i
        · exact Or.inr (Or.inr (Or.inl hci))
        · have hik : i = s1 - 1 := by omega
          have hks : k = s1 := by omega
          exact False.elim (hs1u (by rw [← hik, ← hks]; exact hk))
      · exact Or.inr (Or.inr (Or.inl (by have := hAk.le; omega)))
    · cases hf
  | @vbump i j k h1 h2 hj hjb hk _ ih =>
    intro hi
    have hrk := ((hR _ hi).2.2 h1).2.2 h2 _ hj hjb _ hk
    have hpk := (mem_children_iff.mp hk).2
    have hpj := (mem_children_iff.mp hj).2
    rcases ih (mem_children hk).2 with hA | hle | hbig | ⟨_, hkc0⟩
    · by_cases hkq : k = q
      · subst k
        have hjr : j = r := by rw [hpk] at hpq; exact Option.some.inj hpq
        subst j
        have := e2_of_col (show col M r = (entry M 0 i + 1, entry M 1 i, 1) from hjb)
        omega
      · have hAj : Anc0 M q j := anc0_par hA (Ne.symm hkq) hpk
        by_cases hjq : j = q
        · subst j
          have hir : i = r := by rw [hpj] at hpq; exact Option.some.inj hpq
          subst i
          exact absurd hjb hqb
        · exact Or.inl (anc0_par hAj (Ne.symm hjq) hpj)
    · exact Or.inr (Or.inl (by omega))
    · rcases parent_boundary_s1 hpc0 hs1 hlast hsub hk hbig with hjbig | ⟨rfl, _⟩ | rfl
      · rcases parent_boundary_s1 hpc0 hs1 hlast hsub hj hjbig with hibig | ⟨rfl, rfl⟩ | rfl
        · exact Or.inr (Or.inr (Or.inl hibig))
        · exact absurd hjb hs1b
        · exact absurd he2r h2
      · -- `j = c₀`: its parent is `r`, and `c₀` is not the bump child of `r`
        have hir : i = r := by rw [hpj] at hpc0; exact Option.some.inj hpc0
        subst i
        exact absurd hjb hc0b
      · have := e2_of_col (show col M j = (entry M 0 i + 1, entry M 1 i, 1) from hjb)
        omega
    · subst hkc0
      have hjr : j = r := by rw [hpk] at hpc0; exact Option.some.inj hpc0
      subst j
      have := e2_of_col (show col M r = (entry M 0 i + 1, entry M 1 i, 1) from hjb)
      omega

#print axioms depS_C2_untopped

/-- A child of a column with row 2 equal to `1` is not the target of an upgrade from the column before it. -/
theorem no_next_upg_child_e2 {M : Mat} (hR0 : R0P M) (hZ2 : Z2 M) {p c : Nat}
    (hc : c ∈ children M p) (he2 : entry M 2 p = 1) : upg M (c - 1) ≠ some c := by
  intro hu
  obtain ⟨m, _, hm, hcol, _⟩ := upg_spec hu
  have hpc := (mem_children_iff.mp hc).2
  have hpc' := par_lt M 0 c p hpc
  have he2c : entry M 2 c = entry M 2 m + 1 := e2_of_col hcol
  have he0c : entry M 0 c = entry M 0 m + 1 := by
    have : entry M 0 c = (col M c).1 := rfl
    rw [this, hcol]
  have hmc := par_lt M 1 c m hm
  have hAmc : Anc0 M m c := anc0_of_par M 1 m c hm
  have hAmp : Anc0 M m p := anc0_par hAmc (by omega) hpc
  have he0p := hR0 c p hpc
  have hmp : m = p := by
    by_contra hne
    have := anc0_e0_lt hAmp hne
    omega
  subst hmp
  have := hZ2 c
  omega

#print axioms no_next_upg_child_e2

/-- Field 2 of `T2C2Kids6` alone. -/
def T2C2Kids7 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∀ Lc0 c0, CL M r = Lc0 ++ [c0] → ¬ C2Len1 M q c0 → CL M c0 ≠ [] →
      ∀ s y, σ.o c0 = psi s y z → y ≠ z → ∃ yM, ρ.o c0 = psi s yM z ∧ y ≤ yM

def C2Kids7 (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2Kids7 M ρ r L q

/-- **Field 1 of `C2Kids6` in the upgrade case**: the counted children of `r` before `c₀` keep their `o`. -/
theorem c2Kids6_field1_upg {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} (hCN : Cons (G2 M r L n) σ)
    {Lc0 : List Nat} {c0 : Nat} (hT : CL M r = Lc0 ++ [c0]) (hup : upg M (c0 - 1) = some c0) :
    ∀ d ∈ Lc0, σ.o d = ρ.o d := by
  have hpq := par0_q_t2 hM hS I hlen hr hq hqr
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have he2r : entry M 2 r = 0 := (par2_facts I.z2 (show r + L < M.length by omega) hr).1
  have hqM : q ∈ children M r := mem_children_iff.mpr ⟨by omega, hpq⟩
  have hqb : col M q ≠ bump M r := by
    intro hb
    have := I.be r q hqM hb
    omega
  have hc0CL : c0 ∈ CL M r := by rw [hT]; simp
  have hc0c := cl_mem_children hc0CL
  have hpc0 : par M 0 c0 = some r := (mem_children_iff.mp hc0c).2
  have hc0M : c0 < M.length := (mem_children hc0c).2
  have hrc0 : r < c0 := (mem_children hc0c).1
  have hc0cnt : Counted M r c0 := by simpa using (List.mem_filter.mp hc0CL).2
  have hc0qne : c0 ≠ q := by
    intro heq
    exact hncl ⟨Lc0, by rw [← heq]; exact hT⟩
  have hxr : r + L ∉ children M r := by
    intro hc
    have hp := (mem_children_iff.mp hc).2
    rw [hq] at hp
    exact hqr (Option.some.inj hp)
  have hmax : ∀ d ∈ children M r, d ≤ q := by
    intro d hd
    by_contra hlt
    have hdM := (mem_children hd).2
    have hdx : d ≠ r + L := fun heq => hxr (heq ▸ hd)
    have hpd := (mem_children_iff.mp hd).2
    have h1 := ((par0_spec M).mp hpd).2.2 q (by omega) (by omega)
    have h2' := ((par0_spec M).mp hq).2.1
    have h3 := ((par0_spec M).mp hq).2.2 d (by omega) (by omega)
    omega
  have hc0q : c0 < q := lt_of_le_of_ne (hmax c0 hc0c) hc0qne
  have hsub : ∀ i, r < i → i < M.length → Anc0 M r i := by
    intro i hri hiM
    exact anc_between (anc0_of_par M 2 r (r + L) hr) i (by omega) (by omega)
  -- `c₀` is an upgrade target and counted, so it is not topped
  have hisU : isUpg M c0 = true := by
    unfold isUpg
    rw [List.any_eq_true]
    exact ⟨c0 - 1, List.mem_range.mpr (by omega), by simp [hup]⟩
  have htop : topped M c0 = false := by
    cases ht : topped M c0 with
    | false => rfl
    | true => exact absurd ⟨hisU, ht⟩ hc0cnt.2
  have he2c0 : entry M 2 c0 = 1 := by
    have h1 := upg_target_e2 hup
    have h2' := I.z2 c0
    omega
  -- the last child `s₁` of `c₀`, not its bump child
  obtain ⟨s1, hs1, hlast, hs1b⟩ : ∃ s1, s1 ∈ children M c0 ∧ (∀ c ∈ children M c0, c ≤ s1) ∧
      col M s1 ≠ bump M c0 := by
    unfold topped at htop
    cases hl : (children M c0).getLast? with
    | none => rw [hl] at htop; simp at htop
    | some s1 =>
      rw [hl] at htop
      have hmem : s1 ∈ children M c0 := List.mem_of_getLast? hl
      obtain ⟨A, hA⟩ := List.getLast?_eq_some_iff.mp hl
      have hsorted := children_sorted M c0
      rw [hA] at hsorted
      refine ⟨s1, hmem, ?_, by simpa using htop⟩
      intro c hc
      rw [hA] at hc
      rcases List.mem_append.mp hc with hcA | hcs
      · exact le_of_lt ((List.pairwise_append.mp hsorted).2.2 c hcA s1 (by simp))
      · simp at hcs; omega
  have hs1u : upg M (s1 - 1) ≠ some s1 := no_next_upg_child_e2 I.r0p I.z2 hs1 he2c0
  have hc0s1 := (mem_children hs1).1
  have hag := C_dep_agree hM hS I hz h2 hlen hr hq hqr hn hCN
  have hs : (CL M r).Pairwise (· < ·) := (children_sorted M r).filter _
  rw [hT] at hs
  intro d hd
  have hdc0 : d < c0 := (List.pairwise_append.mp hs).2.2 d hd c0 (by simp)
  have hdCL : d ∈ CL M r := by rw [hT]; exact List.mem_append_left _ hd
  have hdcnt : Counted M r d := by simpa using (List.mem_filter.mp hdCL).2
  have hdM := (mem_children (cl_mem_children hdCL)).2
  have hRd := (I.rank r hrM).2.1 d (cl_mem_children hdCL) hdcnt.1 hdcnt.2
  apply (hag d hdM).1
  intro hD
  rcases depS_C2_untopped I.rank hpq hqb he2r hpc0 hc0cnt.1 hc0q hsub hs1 hlast hs1b hs1u hD hdM with
    hA | hle | hbig | ⟨_, hdc⟩
  · have := hA.le; omega
  · omega
  · omega
  · omega

#print axioms c2Kids6_field1_upg

/-- `C2Kids6` from its field 2 alone. -/
theorem c2Kids6_of7 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (h : C2Kids7 M ρ) : C2Kids6 M ρ := by
  intro r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN Lc0 c0 hT hnLen
  exact ⟨fun hup => c2Kids6_field1_upg hM hS I hz h2 hlen hr hq hqr hncl hn hCN hT hup,
    fun hcl => h r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN Lc0 c0 hT hnLen hcl⟩

/-- **The hypothesis `hK6` of `translation_order_res30` from field 2 of `C2Kids6`** (`C2Kids7`). -/
theorem hK6_of_K7 (hK7 : T2AtV3 (fun M ρ => C2Kids7 M ρ)) : T2AtV3 (fun M ρ => C2Kids6 M ρ) :=
  fun M ρ rk C hz h2 => c2Kids6_of7 C.std C.ne (coreW C.S C.I) hz h2 (hK7 M ρ rk C hz h2)

#print axioms c2Kids6_of7
#print axioms hK6_of_K7

end Ytosk.AQS
