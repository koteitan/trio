import Ytosk.V3AT1QnWit

namespace Ytosk.AT1
open T Ytosk Ytosk.WfQnE2 Ytosk.WfQnE3 Ytosk.WfBad Ytosk.V3Main Ytosk.WfExQ1 Ytosk.WfExQ2

/-- The last summand of a nonzero term is a single term. -/
theorem last_single : ∀ {t : T}, t ≠ z → ∃ s y, last t = psi s y z
  | z, h => absurd rfl h
  | psi a b z, _ => ⟨a, b, rfl⟩
  | psi _ _ (psi c d e), _ => last_single (t := psi c d e) (by simp)

/-- A standard term of cofinality `Ω_{μ+1}` has every summand at or above `Ω_{μ+1}`. -/
theorem allGe_of_cof_big {b μ : T} (hot : isOT b = true) (hc : cof b = .big μ) :
    AllGeT (psi (succ μ) z z) b := by
  have hbz : b ≠ z := by intro h; rw [h] at hc; simp [cof] at hc
  have hl : cof (last b) = .big μ := by rw [cof_last_g]; exact hc
  have hlot : isOT (last b) = true := isOT_last hot
  have hle := om_le_head_of_cof hlot hl
  obtain ⟨s, y, hs⟩ := last_single hbz
  rw [hs] at hle
  have hle' : psi (succ μ) z z ≤ psi s y z := hle
  intro q hq
  rw [← init_app_last b, summands_app] at hq
  rcases List.mem_append.mp hq with h | h
  · have hot' : isOT (app (init b) (psi s y z)) = true := by rw [← hs, init_app_last]; exact hot
    have := WfQrL3.last_le_summands hot' q h
    exact not_lt.mpr (le_trans hle' this)
  · rw [hs] at h
    simp [summands] at h
    rw [h]
    exact not_lt.mpr hle'

/-- `x + t ≠ 0` for a single term `t`. -/
theorem add_single_ne_z (c s y : T) : add c (psi s y z) ≠ z := by
  cases c with
  | z => simp [add]
  | psi a b c' =>
    simp only [add]
    split <;> simp

/-- If `x + t` is a single term `A` and `t` is a single term, then `t = A`. -/
theorem add_eq_single {X0 t A : T} (ht : ∃ s y, t = psi s y z) (hA : ∃ a b, A = psi a b z)
    (he : add X0 t = A) : t = A := by
  obtain ⟨s, y, rfl⟩ := ht
  obtain ⟨a, b, rfl⟩ := hA
  cases X0 with
  | z => simpa [add] using he
  | psi a' b' c' =>
    simp only [add] at he
    split at he
    · exact he
    · exact absurd (T.psi.inj he).2.2 (add_single_ne_z c' s y)

/-- The bump terms are standard. -/
theorem bumpTerm_ot {M : Mat} {ρ : Valn} (hG : Good3 M ρ) (i j : Nat) :
    isOT (bumpTerm M ρ i j) = true := by
  unfold bumpTerm
  split
  · apply isOT_omega
    exact isOT_sumN _ (fun t ht => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
      exact hG.ot_o k (mem_children hk).2)
  · rfl

/-- **The bump grandchild of a candidate has the value of `r`**: if the bump term of `i` is `o(r)`, the last child
`j` of `i` is its bump child and `k` is the last child of `j`, then `o(k) = o(r)`.  `o(r) = ψ_μ(b_r)` is a fixed
point of `ω^·` (`seed_fix`, `cof b_r = Ω_{μ+1}`), `ω^·` is strictly increasing on standard terms, and a sum that
is a single term is its last summand. -/
theorem cand_kid_o {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z) {i j k : Nat}
    {Li K : List Nat} (hch : children M i = Li ++ [j]) (hjb : col M j = bump M i)
    (hchj : children M j = K ++ [k]) (hW : bumpW M ρ i = ρ.o r) : ρ.o k = ρ.o r := by
  have I := C.I
  obtain ⟨hHD, _, _, _, hbr⟩ := qn_setup C hlen h1 hx2 hqr hro
  have hrot := hHD.rot
  have hfix : omega (psi (ρ.v r) br z) = psi (ρ.v r) br z :=
    (seed_fix hrot hbr (allGe_of_cof_big (isOT_arg hrot) hHD.cb)).2
  have hinj : ∀ X, isOT X = true → omega X = psi (ρ.v r) br z → X = psi (ρ.v r) br z := by
    intro X hX he
    rcases lt_trichotomy X (psi (ρ.v r) br z) with h | h | h
    · have := omega_lt_omega hX hrot h
      rw [he, hfix] at this
      exact absurd this (lt_irrefl' _)
    · exact h
    · have := omega_lt_omega hrot hX h
      rw [he, hfix] at this
      exact absurd this (lt_irrefl' _)
  have hjM : j < M.length := (mem_children (show j ∈ children M i by rw [hch]; simp)).2
  have hkM : k < M.length := (mem_children (show k ∈ children M j by rw [hchj]; simp)).2
  -- the exponent of the bump term of `i`
  have hl1 : ∀ u ∈ one :: Li.map (bumpTerm M ρ i), isOT u = true := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact isOT_one
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hu
      exact bumpTerm_ot I.good i d
  have hX : sumN (one :: (children M i).map (bumpTerm M ρ i)) =
      add (sumN (one :: Li.map (bumpTerm M ρ i))) (bumpTerm M ρ i j) := by
    rw [hch, List.map_append, List.map_singleton, ← List.cons_append]
    exact sumN_snoc_add hl1 (bumpTerm_ot I.good i j)
  have hXot : isOT (sumN (one :: (children M i).map (bumpTerm M ρ i))) = true := by
    apply isOT_sumN
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact isOT_one
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hu
      exact bumpTerm_ot I.good i d
  have hW' : omega (sumN (one :: (children M i).map (bumpTerm M ρ i))) = psi (ρ.v r) br z := by
    rw [← hro, ← hW]; rfl
  have h1' := hinj _ hXot hW'
  rw [hX] at h1'
  have hbt : bumpTerm M ρ i j = omega (sumN ((children M j).map ρ.o)) := by
    unfold bumpTerm; rw [if_pos hjb]
  have h2 := add_eq_single (by rw [hbt]; exact omega_psi_form _) ⟨_, _, rfl⟩ h1'
  rw [hbt] at h2
  -- the exponent of the bump term at `j`
  have hYot : isOT (sumN ((children M j).map ρ.o)) = true :=
    isOT_sumN _ (fun t ht => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
      exact I.good.ot_o d (mem_children hd).2)
  have h3 := hinj _ hYot h2
  have hY : sumN ((children M j).map ρ.o) = add (sumN (K.map ρ.o)) (ρ.o k) := by
    rw [hchj, List.map_append, List.map_singleton]
    exact sumN_snoc_add (fun u hu => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hu
      exact I.good.ot_o d (mem_children (show d ∈ children M j by rw [hchj]; simp [hd])).2)
      (I.good.ot_o k hkM)
  rw [hY] at h3
  rw [hro]
  exact add_eq_single (o_psi_form I.cons hkM) ⟨_, _, rfl⟩ h3

/-- The node of a diagonal point: its argument is nonzero, of cofinality `Ω_{μ+1}`. -/
theorem diag_node {a b μ t : T} (h : DiagAt a b μ t) : b ≠ z ∧ cof b = .big μ := by
  induction h with
  | here hb hc _ => exact ⟨hb, hc⟩
  | rest _ ih => exact ih
  | arg _ _ _ ih => exact ih
  | sub _ _ _ ih => exact ih

/-- A diagonal point `ψ_a(B)` of the term `ψ_s(B)` is the term itself. -/
theorem diag_same_idx {a s B ν : T} (h : DiagAt a B ν (psi s B z)) : a = s := by
  have hBn := diag_node h
  cases h with
  | here => rfl
  | arg _ _ hd =>
    have hh := hd.cof_omega
    rw [hBn.2] at hh
    contradiction
  | sub _ _ _ => exact False.elim (hBn.1 rfl)

/-- **The residual on the parent of `r`**: if `o(P₀ r)` is in `D` and `o(P₀ r) = o(r)`, then `r` upgrades to
`P₀(r)`. -/
def QnUpgR (M : Mat) (ρ : Valn) (x r : Nat) : Prop :=
  ∀ p, par M 0 r = some p → DepX M x true p → ρ.o p = ρ.o r → upg M r = some p

/-- **An `o` call of `D` before `r` with the value of `r` is the parent of `r`** (given `QnUpgR`).
Descend along the counted child in `D`: the frame is triggered with the argument `b_r` unchanged (otherwise the
last summand of `b_r` would be an `o` value of cofinality `ω`), so the child has the value of `r` too; if the child
is not `r`, it is `P₀(r)` by induction, `r` upgrades to it, and its `v` is above the `v` of its row-1 parent, which
is the column we started from. -/
theorem o_eq_parent {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z)
    (hU : QnUpgR M ρ (r + L) r) :
    ∀ n k', r - k' ≤ n → k' < r → DepX M (r + L) true k' → ρ.o k' = ρ.o r → par M 0 r = some k' := by
  have S := C.S
  have I := C.I
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  have hrx : r < r + L := par_lt M 1 (r + L) r h1
  obtain ⟨q, hq⟩ := par0_of_anc hA (by omega)
  obtain ⟨hHD, hox, _, _, hbr⟩ := qn_setup C hlen h1 hx2 hqr hro
  have hF1 : ∀ i, r < i → i < r + L → DepX M (r + L) true i → ¬ DepX M (r + L) false i →
      lt (ρ.v r) (ρ.v i) = true :=
    fun i h2 h3 h4 h5 => hF1_t1 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab h1 I.cons I.good I.rank i h2 h3 h4 h5
  have hOS := hOS_t1 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hq
  have hS2 := hS2_t1 S.r0p hA (by omega)
  have hS3 := hS3_t1 h1 hA (by omega) hlen S.r0p S.z2 S.sibDec S.z1c
  have hH := WfQnH3.hole0 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hq I.cons I.good I.kd I.td hrx hA hro
    hHD.cb rfl hbr hox hF1 hOS hS2 hS3
  intro n
  induction n with
  | zero => intro k' hle hkr; omega
  | succ n ih =>
    intro k' hle hkr hD ho
    have hk'x : k' < r + L := by omega
    have hk'M : k' < M.length := by omega
    rcases hOS k' hk'x hD with ⟨_, hnc⟩ | ⟨hv, Lc, cD, R, hch, hcb, hcu, hR, hLnd⟩
    · have h0 := o_nocnt I.cons I.good hk'M hnc
      rw [ho, hro] at h0
      exact absurd (T.psi.inj h0).2.1 hbr
    · have hcDm : cD ∈ children M k' := by rw [hch]; simp
      have hcDM := (mem_children hcDm).2
      have hk'cD := (mem_children hcDm).1
      have hpc : par M 0 cD = some k' := (mem_children_iff.mp hcDm).2
      -- `cD` is in `D`
      have hDc : DepX M (r + L) true cD := by
        cases hD with
        | leaf => omega
        | @ochild _ c0 hc0 hcb0 hcu0 hdc =>
          rw [hch] at hc0
          rcases List.mem_append.mp hc0 with h | h
          · exact absurd hdc (hLnd c0 h ⟨hcb0, hcu0⟩)
          · rcases List.mem_cons.mp h with h2 | h2
            · rw [← h2]; exact hdc
            · rcases hR c0 h2 with h3 | h3
              · exact absurd h3 hcb0
              · exact absurd h3 hcu0
        | ov h' => exact absurd h' hv
      -- `cD ≤ r`
      have hcDr : cD ≤ r := by
        by_contra hn
        have hA' : Anc0 M r cD := anc_between hA cD (by omega) (by omega)
        have := (anc0_par hA' (by omega) hpc).le
        omega
      have hframe := o_frame I.cons I.good hk'M hch hcb hcu hR hcDM
      obtain ⟨s1, y1, hsy⟩ := o_psi_form I.cons hcDM
      have hcot : isOT (psi s1 y1 z) = true := by rw [← hsy]; exact I.good.ot_o cD hcDM
      rw [hsy, spArg_single, ho, hro] at hframe
      have hvk : ρ.v r = ρ.v k' := (T.psi.inj hframe).1
      have hstep : br = step (ρ.v k') (preState M ρ k' Lc) s1 y1 z := (T.psi.inj hframe).2.1
      obtain ⟨a', ha', hDiag⟩ := (hH true cD hDc (Or.inl (by omega))).2 hcDr
      have hDiag' : DiagAt a' br (ρ.v r) (psi s1 y1 z) := by rw [← hsy]; exact hDiag
      rcases step_cases (a := ρ.v k') (b := preState M ρ k' Lc) hcot with ⟨Bq, he⟩ | ⟨he, _, _, _, hlt2⟩
      · exfalso
        have hc := hHD.cb
        rw [hstep, he, cof_app _ (by simp), hDiag'.cof_omega] at hc
        cases hc
      · rw [he] at hstep
        subst hstep
        have hs1 : a' = s1 := diag_same_idx hDiag'
        have hle1 : ¬ ρ.v r < s1 := by rw [← hs1]; exact ha'
        have hge1 : s1 = ρ.v r := by
          have h2 : psi (ρ.v k') z z < psi s1 br z := hlt2
          rw [psi_lt_psi_z_iff, ← hvk] at h2
          rcases h2 with h | ⟨h, _⟩
          · exact absurd h hle1
          · exact h.symm
        have hoc : ρ.o cD = ρ.o r := by rw [hsy, hro, hge1]
        rcases Nat.eq_or_lt_of_le hcDr with heq | hlt
        · rw [← heq]; exact hpc
        · exfalso
          have hp := ih cD (by omega) hlt hDc hoc
          have hu := hU cD hp hDc hoc
          obtain ⟨m, _, hm1k, _, _⟩ := upg_spec hu
          obtain ⟨g, hg1, hg0, he1, _⟩ := upg_facts hu
          have hmk : par M 1 cD = some k' := by
            obtain ⟨m', hm', hm'k, _, _⟩ := upg_spec hu
            rw [hg1] at hm'
            have : g = m' := Option.some.inj hm'
            rw [hpc] at hg0
            have : k' = g := Option.some.inj hg0
            rw [hm'k]; congr 1; omega
          have he1c : entry M 1 cD ≠ 0 := by rw [he1]; exact (upg_e12 hu).1
          have hvlt := v_par1_lt I.cons I.good I.rank (rk false cD) cD k' le_rfl hcDM he1c hmk
          obtain ⟨Y, hoY⟩ := o_form I.cons I.good hcDM
          rw [hsy] at hoY
          have hvc : s1 = ρ.v cD := (T.psi.inj hoY).1
          rw [← hvc, hge1, hvk] at hvlt
          exact lt_irrefl' _ hvlt

/-- **The bump grandchild in `D` of a `v` call of `D` with bump term `o(r)` is `r`** (given `QnUpgR`).
The grandchild `k` has `o(k) = o(r)` (`cand_kid_o`) and `k ≤ r` (`hS3_t1`); if `k < r`, then `k = P₀(r)`
(`o_eq_parent`), `r` upgrades to `k`, and `k` has row 2 one above its parent, the bump child, whose row 2 is 1. -/
theorem wcand_grand {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z)
    (hU : QnUpgR M ρ (r + L) r) {i : Nat} (hi : i < r + L) (hdi : DepX M (r + L) false i)
    (hW : bumpW M ρ i = ρ.o r) :
    ∃ Li K j, children M i = Li ++ [j] ∧ col M j = bump M i ∧ children M j = K ++ [r] ∧
      (∀ d ∈ K, ¬ DepX M (r + L) true d) ∧
      (∀ d ∈ Li, ∀ e ∈ children M d, ¬ DepX M (r + L) true e) := by
  have S := C.S
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  obtain ⟨q, hq⟩ := par0_of_anc hA (by have := par_lt M 1 (r + L) r h1; omega)
  have hir := cand_before C hlen h1 hx2 hqr hro hi hdi hW
  have h2i := cand_e2 C hlen h1 hx2 hqr hro hi hdi hW
  obtain ⟨_, _, hsh⟩ := dv_shape hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hq hi hdi
  rcases hsh with ⟨h0, _⟩ | ⟨_, Li, K, j, k, hch, hjb, hchj, hdk, hKnd, hLnd⟩
  · exact absurd h0 h2i
  have hj : j ∈ children M i := by rw [hch]; simp
  have hk : k ∈ children M j := by rw [hchj]; simp
  have hkr : k ≤ r := hS3_t1 h1 hA (by have := par_lt M 1 (r + L) r h1; omega) hlen S.r0p S.z2 S.sibDec S.z1c
    i j k (by omega) hj hjb hk hdk
  have hkeq : k = r := by
    by_contra hn
    have hklt : k < r := by omega
    have hok := cand_kid_o C hlen h1 hx2 hqr hro hch hjb hchj hW
    have hp := o_eq_parent C hlen h1 hx2 hqr hro hU (r - k) k le_rfl hklt hdk hok
    have hu := hU k hp hdk hok
    obtain ⟨g, hg1, hg0, _, _⟩ := upg_facts hu
    obtain ⟨m', hm', _, hcol', _⟩ := upg_spec hu
    have hgj : g = j := by
      rw [(mem_children_iff.mp hk).2] at hg0
      exact (Option.some.inj hg0).symm
    have hm'g : m' = g := by rw [hg1] at hm'; exact (Option.some.inj hm').symm
    have h2k : entry M 2 k = entry M 2 j + 1 := by
      rw [e2_of_col hcol', hm'g, hgj]
    have h2j : entry M 2 j = 1 := e2_of_col (show col M j = (entry M 0 i + 1, entry M 1 i, 1) from hjb)
    have := S.z2 k
    omega
  subst hkeq
  exact ⟨Li, K, j, hch, hjb, hchj, hKnd, fun d hd e he => (hLnd d hd e he).2⟩

/-- **The field `kids` from `QnUpgR`.** -/
theorem kids_of_upgR {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z)
    (hU : QnUpgR M ρ (r + L) r) {ζ : T} {i : Nat} (hB : BadSet M (r + L) ρ r ζ i) :
    ∀ j ∈ children M i, col M j = bump M i → ∀ k ∈ children M j, DepX M (r + L) true k → r ≤ k := by
  obtain ⟨hi, hdi, _, _, _, hW, _⟩ := hB
  obtain ⟨Li, K, j0, hch, _, hchj, hKnd, hLnd⟩ := wcand_grand C hlen h1 hx2 hqr hro hU hi hdi hW
  intro j hj _ k hk hdk
  have hjj : j = j0 := by
    rw [hch] at hj
    rcases List.mem_append.mp hj with h | h
    · exact absurd hdk (hLnd j h k hk)
    · simpa using h
  subst hjj
  rw [hchj] at hk
  rcases List.mem_append.mp hk with h | h
  · exact absurd hdk (hKnd k h)
  · have : k = r := by simpa using h
    omega

/-- A `v` call of `D` with bump term `o(r)` is `P₀(P₀(r))`. -/
theorem wcand_unique {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z)
    (hU : QnUpgR M ρ (r + L) r) {i i' : Nat} (hi : i < r + L) (hdi : DepX M (r + L) false i)
    (hW : bumpW M ρ i = ρ.o r) (hi' : i' < r + L) (hdi' : DepX M (r + L) false i')
    (hW' : bumpW M ρ i' = ρ.o r) : i = i' := by
  obtain ⟨Li, K, j, hch, _, hchj, _, _⟩ := wcand_grand C hlen h1 hx2 hqr hro hU hi hdi hW
  obtain ⟨Li', K', j', hch', _, hchj', _, _⟩ := wcand_grand C hlen h1 hx2 hqr hro hU hi' hdi' hW'
  have hr : par M 0 r = some j := (mem_children_iff.mp (show r ∈ children M j by rw [hchj]; simp)).2
  have hr' : par M 0 r = some j' := (mem_children_iff.mp (show r ∈ children M j' by rw [hchj']; simp)).2
  have hjj : j = j' := by rw [hr] at hr'; exact Option.some.inj hr'
  subst hjj
  have hj : par M 0 j = some i := (mem_children_iff.mp (show j ∈ children M i by rw [hch]; simp)).2
  have hj' : par M 0 j = some i' := (mem_children_iff.mp (show j ∈ children M i' by rw [hch']; simp)).2
  rw [hj] at hj'; exact Option.some.inj hj'

#print axioms allGe_of_cof_big
#print axioms cand_kid_o
#print axioms o_eq_parent
#print axioms wcand_grand
#print axioms kids_of_upgR
#print axioms wcand_unique

end Ytosk.AT1
