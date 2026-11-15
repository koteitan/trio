import Ytosk.V3InvRes

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

/-- A column step crossing the bad root's index must enter its o-call. -/
theorem colStep_cross_badRoot {M : Mat} (S : SInv M) {rk : Bool → Nat → Nat}
    (hR : Rk M rk) {x r : Nat} (hx : x + 1 = M.length) (h1 : par M 1 x = some r)
    (hnr : ¬ DepX M x false r) {c d : ColCall} (hs : ColStep M c d)
    (hd : DepX M x d.1 d.2) (hcr : c.2 < r) (hrd : r ≤ d.2) : d = (true, r) := by
  have hdM := (WfQnL4.depX_rk hR (by omega) hd).1
  have hdx : d.2 ≤ x := by omega
  have hrA := anc0_of_par M 1 r x h1
  cases hs with
  | @counted i e L hi hCL =>
    by_cases he : e = r
    · subst e; rfl
    · have her : r < e := by omega
      have hem : e ∈ CL M i := by rw [hCL]; simp
      have hpi := (mem_children_iff.mp (cl_mem_children hem)).2
      have hrE := anc_between hrA e hrd hdx
      have hh := (anc0_par hrE (by omega) hpi).le
      omega
  | @uncounted i _ _ => change i < r at hcr; change r ≤ i at hrd; omega
  | @upgrade i k hi h10 h20 hu =>
    obtain ⟨_, _, _, _, hcase⟩ := upg_spec hu
    rcases hcase with he | ⟨_, hki⟩
    · have hkr : k = r := by omega
      exact False.elim (hnr (by simpa only [hkr] using hd))
    · omega
  | @bump i j k J R K hi h10 h20 hch hb htail hk =>
    by_cases hkr : k = r
    · subst k; rfl
    · have hrk : r < k := by omega
      have hkm : k ∈ children M j := by rw [hk]; simp
      have hjm : j ∈ children M i := by rw [hch]; simp
      have hpk := (mem_children_iff.mp hkm).2
      have hpj := (mem_children_iff.mp hjm).2
      have hArK := anc_between hrA k hrd hdx
      have hArJ := anc0_par hArK (by omega) hpk
      by_cases hjr : j = r
      · subst j
        have hr2 : entry M 2 r = 1 := e2_of_col hb
        exact False.elim (no_par1_of_e2 S.z1c (by omega) hr2 h1)
      · have hh := (anc0_par hArJ (by omega) hpj).le
        omega

/-- Any column walk from at or before the bad root to the last o-call visits o(r). -/
theorem colPath_hits_badRoot {M : Mat} (S : SInv M) {rk : Bool → Nat → Nat}
    (hR : Rk M rk) {x r : Nat} (hx : x + 1 = M.length) (h1 : par M 1 x = some r)
    (hnr : ¬ DepX M x false r) {c : ColCall}
    (hp : ColPath M c (true, x)) (hcr : c.2 ≤ r) : ColPath M c (true, r) := by
  have hrx : r < x := par_lt M 1 x r h1
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => omega
  | @head c d hs htail ih =>
    have hcD : DepX M x c.1 c.2 := colStep_dep hs (colPath_dep htail DepX.leaf)
    by_cases he : c.2 = r
    · cases c with
      | mk b i =>
        change i = r at he
        subst i
        cases b
        · exact False.elim (hnr hcD)
        · exact .refl
    · have hclt : c.2 < r := by omega
      by_cases hdr : d.2 ≤ r
      · exact (ih hdr).head hs
      · have hdD := colPath_dep htail DepX.leaf
        have he := colStep_cross_badRoot S hR hx h1 hnr hs hdD hclt (by omega)
        subst d
        exact .single hs

/-- The deterministic walk of any ancestor of r meets the bad root's own o-frame. -/
theorem ancestor_path_hits_badRoot {M : Mat} (hX : SInvX M) {rk : Bool → Nat → Nat}
    (hR : Rk M rk) {x r d : Nat} (hx : x + 1 = M.length)
    (h1 : par M 1 x = some r) (hx2 : entry M 2 x = 0) (hdr : Anc0 M d r) :
    ColPath M (true, d) (true, r) := by
  have S := hX.toSInv
  have hrx : r < x := par_lt M 1 x r h1
  have hdx := hdr.trans (anc0_of_par M 1 r x h1)
  have he : EndAt M d x := by
    refine ⟨hdx.le, (fun t hdt htx => anc_between hdx t hdt htx), ?_⟩
    intro hh
    have := anc0_lt_len hh (by have := hdx.le; omega : d ≠ x + 1)
    omega
  have hp := colPath_to_last_o hX hx hx2 he
  have hn : ¬ DepX M x false r := by
    have hre : r + (x - r) = x := by omega
    have hh := not_depX_v_r1 (r := r) (L := x - r) (by omega : r + (x - r) + 1 = M.length)
      S.r0p S.z2 S.sibDec S.z1c S.uat S.uab (by simpa only [hre] using h1)
      (by simpa only [hre] using hx2)
    simpa only [hre] using hh
  exact colPath_hits_badRoot S hR hx h1 hn hp hdr.le

/-- At the bad root, the o-value is of omega cofinality. -/
theorem badRoot_cof_omega {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hX : SInvX M) (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk)
    {x r : Nat} (hx : x + 1 = M.length) (h1 : par M 1 x = some r) (hx2 : entry M 2 x = 0) :
    cof (ρ.o r) = .omega := by
  obtain ⟨B, ho, hB, hc⟩ := badRoot_argument_cof hX hC hG hR hx h1 hx2
  have hd : DiagAt (ρ.v r) B (ρ.v r) (ρ.o r) := by
    rw [ho]
    exact DiagAt.here hB hc (lt_irrefl' _)
  exact hd.cof_omega

/-- A frame with a lower index keeps omega cofinality, even if rewriting exposes a big argument. -/
theorem cof_frame_omega {s y v pre : T} (hot : isOT (psi s y z) = true)
    (hc : cof (psi s y z) = .omega) : cof (psi v (step v pre s y z) z) = .omega := by
  rcases step_cases (a := v) (b := pre) hot with ⟨A, he⟩ | ⟨he, _, hy, _, htr⟩
  · rw [he]
    have hne : app A (psi s y z) ≠ z := by intro hh; have := (app_eq_z hh).2; contradiction
    have hco : cof (app A (psi s y z)) = .omega := by rw [cof_app _ (by simp), hc]
    have hns : isSucc (app A (psi s y z)) = false := by
      apply Bool.eq_false_iff.mpr
      intro hs
      have hh := cof_of_isSucc hs
      rw [hco] at hh
      contradiction
    unfold cof
    rw [if_neg hne, if_neg (by rw [hns]; simp), hco]
  · rw [he]
    have hvs : v ≤ s := le_of_not_gt (not_lt_of_trig htr)
    by_cases hs : isSucc y = true
    · simp [cof, hy, hs]
    · simp only [cof, if_neg hy, if_neg hs] at hc ⊢
      cases hcy : cof y with
      | zero => simp [hcy] at hc
      | succ => simp [hcy] at hc
      | omega => simp
      | big μ =>
        have hμs : ¬ lt μ s = true := by
          intro hlt
          simp [hcy, hlt] at hc
        have hμv : ¬ lt μ v = true := fun hlt => hμs (lt_of_lt_of_le hlt hvs)
        simp [hμv]

/-- Pure-term obstruction to inferring omega cofinality of a frame's argument. -/
theorem frame_argument_cof_counterexample :
    let Y := psi (succ one) z z
    isOT (psi one Y z) = true ∧
    cof (psi one Y z) = .omega ∧
    cof (step one z one Y z) = .big one ∧
    cof (psi one (step one z one Y z) z) = .omega := by
  decide


/-- A top diagonal node at an ancestor has the same argument and cofinality index as the bad root. -/
theorem ancestor_top_signature {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hX : SInvX M) (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk)
    {x r d : Nat} (hx : x + 1 = M.length) (h1 : par M 1 x = some r)
    (hx2 : entry M 2 x = 0) (hdr : Anc0 M d r) {B ν : T}
    (hD : DiagAt (ρ.v d) B ν (ρ.o d)) :
    ∃ Br, ρ.o r = psi (ρ.v r) Br z ∧ B = Br ∧ ν = ρ.v r ∧ ρ.v d ≤ ρ.v r := by
  obtain ⟨Br, ho, hn, hc⟩ := badRoot_argument_cof hX hC hG hR hx h1 hx2
  have hrD : DiagAt (ρ.v r) Br (ρ.v r) (ρ.o r) := by
    rw [ho]
    exact DiagAt.here hn hc (lt_irrefl' _)
  have hp := ancestor_path_hits_badRoot hX hR hx h1 hx2 hdr
  obtain ⟨a', hdD⟩ := colPath_diag hC hG hp hrD
  obtain ⟨_, hB, hν⟩ := WfCofC2.diagAt_unique hD hdD
  refine ⟨Br, ho, hB, hν, ?_⟩
  have hh := diag_node_index hD
  rw [hν] at hh
  exact le_of_not_gt hh

/-- The remaining top-node case is impossible whenever the ancestor's v-value exceeds v(r). -/
theorem ancestor_top_excluded_of_level {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hX : SInvX M) (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk)
    {x r d : Nat} (hx : x + 1 = M.length) (h1 : par M 1 x = some r)
    (hx2 : entry M 2 x = 0) (hdr : Anc0 M d r) (hlev : ρ.v r < ρ.v d)
    {B ν : T} (hD : DiagAt (ρ.v d) B ν (ρ.o d)) : False := by
  obtain ⟨_, _, _, _, hh⟩ := ancestor_top_signature hX hC hG hR hx h1 hx2 hdr hD
  exact not_lt_of_ge hh hlev

#print axioms colStep_cross_badRoot
#print axioms colPath_hits_badRoot
#print axioms ancestor_path_hits_badRoot
#print axioms badRoot_cof_omega
#print axioms cof_frame_omega
#print axioms frame_argument_cof_counterexample
#print axioms ancestor_top_signature
#print axioms ancestor_top_excluded_of_level

end Ytosk.V3Main.SeedPF
