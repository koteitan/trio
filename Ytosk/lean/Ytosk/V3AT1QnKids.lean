/-
**t = 1, q ≠ r: the witness residual and `kids` from one condition on the parent of `r` (agent T1, 2026-11-16).**

`QnUpgR M ρ x r`: if `p = P₀(r)` has `o(p)` in `D` and `o(p) = o(r)`, then `r` upgrades to `p`.
(Measured: `o(P₀ r) = o(r)` holds at 30,542 of 119,521 sources of the capped sample, and `r` upgrades to `P₀(r)` at
every one of them.)

- `cand_kid_o`: if the bump term of `i` is `o(r)`, the bump grandchild `k` of `i` in `D` has `o(k) = o(r)`
  (`o(r)` is a fixed point of `ω^·`, `ω^·` is strictly increasing, a sum that is a single term is its last summand).
- `o_eq_parent`: an `o` call of `D` before `r` with the value of `r` is `P₀(r)` (given `QnUpgR`): the frames on the
  way down keep the argument `b_r`, and an upgrade target has its `v` above the `v` of its row-1 parent.
- `wcand_grand`, `wcand_unique`: a `v` call of `D` with bump term `o(r)` has `r` as the last child of its bump
  child; so it is `P₀(P₀(r))`, and there is only one.  `kids_of_upgR`: the field `kids`.
- `upg_chain_bump`: a `v` call of `D` whose value ends with `o(r)` leads through upgrades to a bump call with bump
  term `o(r)`.
- `wit_core`, `qnWitV_of_upgR`: the witness residual `QnWitV` (hence the closure claim `inn`).
- `rest_clean`: without bad calls at the seed the field `rest` is vacuous.
- `hQN_of_res6`: `HQNInputsV3` from `HFrameV3` and `HQNRes6V3`, whose two fields are `QnUpgR` (asked only when some
  `v` call of `D` has the bump term `o(r)`) and the four fields `vlt`, `window`, `rest`, `carry` (asked only when
  there is a bad call at the seed).
-/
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

/-- `x + t = t` for a single term `t` forces `x < t`. -/
theorem lt_of_add_absorb {V a b : T} (he : add V (psi a b z) = psi a b z) : V < psi a b z := by
  cases V with
  | z => exact T.z_lt_psi _ _ _
  | psi a' b' c' =>
    simp only [add] at he
    split at he
    · rename_i hlt
      have h1 : psi a' b' z < psi a b z := hlt
      exact psi_lt_psi_z_iff.mpr (psi_lt_psi_z_iff.mp h1)
    · exact absurd (T.psi.inj he).2.2 (add_single_ne_z c' a b)

/-- The last summand of `x + t` is `t`, for a single term `t`. -/
theorem last_add_single (V s y : T) : last (add V (psi s y z)) = psi s y z := by
  obtain ⟨P, he, _⟩ := add_eq_app_prefix V (psi s y z)
  rw [he, WfQrL12.last_app_single]

/-- The bump term is a standard single term. -/
theorem bumpW_single {M : Mat} {ρ : Valn} (hG : Good3 M ρ) (i : Nat) : Single (bumpW M ρ i) := by
  refine ⟨?_, omega_psi_form _⟩
  unfold bumpW
  apply isOT_omega
  apply isOT_sumN
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact isOT_one
  · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hu
    exact bumpTerm_ot hG i d

/-- The value of a bump call: `v(i) = v(P₁ i) + W_i`. -/
theorem v_bump_eq {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ) {i : Nat} (hiM : i < M.length)
    (h1i : entry M 1 i ≠ 0) (h2i : entry M 2 i ≠ 0) :
    ρ.v i = add (vOpt ρ (par M 1 i)) (bumpW M ρ i) := by
  rw [(hC i hiM).2]
  unfold vRhs
  rw [if_neg h1i, if_neg h2i]
  have e : omega (sumN (one :: (children M i).map (bumpTerm M ρ i))) = bumpW M ρ i := rfl
  rw [e, sf_ot (isOT_add (vOpt_ot hG hiM) (bumpW_single hG i).1)]

/-- **Along the upgrades to a bump call**: a `v` call `d` of `D` whose value ends with `o(r)` leads, through
upgrades to the next column, to a bump call `c` of `D` with bump term `o(r)`. -/
theorem upg_chain_bump {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0) :
    ∀ n d, r + L - d ≤ n → d < r + L → DepX M (r + L) false d → last (ρ.v d) = ρ.o r →
      ∃ c, c < r + L ∧ DepX M (r + L) false c ∧ bumpW M ρ c = ρ.o r ∧ (c ≠ d → ∃ e, upg M e = some c) := by
  have S := C.S
  have I := C.I
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  obtain ⟨q, hq⟩ := par0_of_anc hA (by have := par_lt M 1 (r + L) r h1; omega)
  intro n
  induction n with
  | zero => intro d hle hd; omega
  | succ n ih =>
    intro d hle hd hdd hlast
    have hdM : d < M.length := by omega
    obtain ⟨h1d, _, hsh⟩ := dv_shape hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hq hd hdd
    rcases hsh with ⟨h2d, hu, hd1, hdd1⟩ | ⟨h2d, _⟩
    · -- upgrade to `d + 1`
      obtain ⟨m, _, hm1, _, _⟩ := upg_spec hu
      have h1d1 := (dv_shape hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hq hd1 hdd1).1
      have hvlt := v_par1_lt I.cons I.good I.rank (rk false (d + 1)) (d + 1) m le_rfl (by omega) h1d1 hm1
      have hvz : ρ.v (d + 1) ≠ z := by
        intro h0; rw [h0] at hvlt; exact T.not_lt_z _ hvlt
      obtain ⟨s, y, hs⟩ := last_single hvz
      have hSg : Single (last (ρ.v (d + 1))) := ⟨isOT_last (I.good.ot_v (d + 1) (by omega)), s, y, hs⟩
      obtain ⟨B, hB⟩ := upg_valL I.cons hdM h1d h2d hu hSg (vOpt_ot I.good hdM)
      have hl : last (ρ.v (d + 1)) = ρ.o r := by
        rw [hB, hs, WfQrL12.last_app_single] at hlast
        rw [hs]; exact hlast
      obtain ⟨c, hc, hdc, hWc, hce⟩ := ih (d + 1) (by omega) hd1 hdd1 hl
      refine ⟨c, hc, hdc, hWc, fun _ => ?_⟩
      by_cases hcd : c = d + 1
      · exact ⟨d, by rw [hcd]; exact hu⟩
      · exact hce hcd
    · -- a bump call
      refine ⟨d, hd, hdd, ?_, fun h => absurd rfl h⟩
      obtain ⟨_, s, y, hs⟩ := bumpW_single I.good d
      rw [v_bump_eq I.cons I.good hdM h1d h2d, hs, last_add_single] at hlast
      rw [hs]; exact hlast

/-- **The witness core** (given `QnUpgR`): if some `o` call `c′ < r` of `D` has an argument ending with `Ω_A`,
`A = o(r)`, and `i` is a bad-shaped `v` call of `D` with bump term `A`, then `v(P₁ i) < A`.
Descend along the counted child `cD` in `D`.  If the frame keeps the argument (`step = y1`), `cD` has the same
property.  Otherwise the last summand of the argument is `o(cD) = Ω_A`, so `cD` has no counted child and
`v(cD) = A`; following the upgrades (`upg_chain_bump`) gives a bump call with bump term `A`, which is `i`
(`wcand_unique`); no column upgrades to `i`, so `cD = i` and `v(i) = v(P₁ i) + A = A`. -/
theorem wit_core {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z)
    (hU : QnUpgR M ρ (r + L) r) {i : Nat} (hi : i < r + L) (hdi : DepX M (r + L) false i)
    (hbs : BadShape1 M i) (hW : bumpW M ρ i = ρ.o r) :
    ∀ n c', r - c' ≤ n → c' < r → DepX M (r + L) true c' → ∀ s y, ρ.o c' = psi s y z →
      last y = psi (ρ.o r) z z → vOpt ρ (par M 1 i) < ρ.o r := by
  have S := C.S
  have I := C.I
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  have hrx : r < r + L := par_lt M 1 (r + L) r h1
  obtain ⟨q, hq⟩ := par0_of_anc hA (by omega)
  obtain ⟨hHD, _, _, _, hbr⟩ := qn_setup C hlen h1 hx2 hqr hro
  have hOS := hOS_t1 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hq
  have hDA : DiagAt (ρ.v r) br (ρ.v r) (psi (ρ.v r) br z) := DiagAt.here hbr hHD.cb (lt_irrefl' _)
  have hDΩ : DiagAt (ρ.v r) br (ρ.v r) (psi (psi (ρ.v r) br z) z z) :=
    DiagAt.sub (by simp) hDA.not_succ hDA
  have hcΩ : cof (psi (ρ.o r) z z) = .omega := by rw [hro]; exact hDΩ.cof_omega
  intro n
  induction n with
  | zero => intro c' hle hc'; omega
  | succ n ih =>
    intro c' hle hc'r hD s y ho hlast
    have hc'x : c' < r + L := by omega
    have hc'M : c' < M.length := by omega
    rcases hOS c' hc'x hD with ⟨_, hnc⟩ | ⟨hv, Lc, cD, R, hch, hcb, hcu, hR, hLnd⟩
    · exfalso
      have h0 := o_nocnt I.cons I.good hc'M hnc
      rw [ho] at h0
      have hy : y = z := (T.psi.inj h0).2.1
      rw [hy] at hlast
      simp [last] at hlast
    · have hcDm : cD ∈ children M c' := by rw [hch]; simp
      have hcDM := (mem_children hcDm).2
      have hc'cD := (mem_children hcDm).1
      have hpc : par M 0 cD = some c' := (mem_children_iff.mp hcDm).2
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
      have hcDr : cD ≤ r := by
        by_contra hn
        have hA' : Anc0 M r cD := anc_between hA cD (by omega) (by omega)
        have := (anc0_par hA' (by omega) hpc).le
        omega
      have hframe := o_frame I.cons I.good hc'M hch hcb hcu hR hcDM
      obtain ⟨s1, y1, hsy⟩ := o_psi_form I.cons hcDM
      have hcot : isOT (psi s1 y1 z) = true := by rw [← hsy]; exact I.good.ot_o cD hcDM
      rw [hsy, spArg_single, ho] at hframe
      have hstep : y = step (ρ.v c') (preState M ρ c' Lc) s1 y1 z := (T.psi.inj hframe).2.1
      rcases step_cases (a := ρ.v c') (b := preState M ρ c' Lc) hcot with ⟨Bq, he⟩ | ⟨he, _, _, _, _⟩
      · -- the last summand of the argument is `o(cD)`
        rw [hstep, he, WfQrL12.last_app_single] at hlast
        have hs1 : s1 = ρ.o r := (T.psi.inj hlast).1
        have hy1 : y1 = z := (T.psi.inj hlast).2.1
        rw [hy1] at hsy
        rcases Nat.eq_or_lt_of_le hcDr with heq | hlt
        · exfalso
          rw [heq, hro] at hsy
          exact hbr (T.psi.inj hsy).2.1
        · have hcDx : cD < r + L := by omega
          rcases hOS cD hcDx hDc with ⟨hvD, hncD⟩ | ⟨_, Lc2, c2, R2, hch2, hcb2, hcu2, hR2, _⟩
          · have h0 := o_nocnt I.cons I.good hcDM hncD
            rw [hsy] at h0
            have hvA : ρ.v cD = ρ.o r := by rw [← (T.psi.inj h0).1, hs1]
            have hl : last (ρ.v cD) = ρ.o r := by rw [hvA, hro]; rfl
            obtain ⟨c, hc, hdc, hWc, hce⟩ :=
              upg_chain_bump C hlen h1 hx2 (r + L - cD) cD le_rfl hcDx hvD hl
            have hci : c = i := wcand_unique C hlen h1 hx2 hqr hro hU hc hdc hWc hi hdi hW
            by_cases hcd : c = cD
            · have hiD : i = cD := by rw [← hci, hcd]
              have h1i := (dv_shape hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hq hi hdi).1
              have h2i := cand_e2 C hlen h1 hx2 hqr hro hi hdi hW
              have hvi := v_bump_eq I.cons I.good (show i < M.length by omega) h1i h2i
              rw [hiD, hvA, ← hiD, hW, hro] at hvi
              rw [hro]
              exact lt_of_add_absorb hvi.symm
            · exfalso
              obtain ⟨e, he'⟩ := hce hcd
              obtain ⟨_, _, _, _, _, _, hno⟩ := hbs
              rw [hci] at he'
              exact hno e (by have := upg_succ_lt he'; omega) he'
          · exfalso
            have hc2M := (mem_children (show c2 ∈ children M cD by rw [hch2]; simp)).2
            have hf2 := o_frame I.cons I.good hcDM hch2 hcb2 hcu2 hR2 hc2M
            obtain ⟨s2, y2, hsy2⟩ := o_psi_form I.cons hc2M
            have hcot2 : isOT (psi s2 y2 z) = true := by rw [← hsy2]; exact I.good.ot_o c2 hc2M
            rw [hsy2, spArg_single, hsy] at hf2
            have hz : z = step (ρ.v cD) (preState M ρ cD Lc2) s2 y2 z := (T.psi.inj hf2).2.1
            rcases step_cases (a := ρ.v cD) (b := preState M ρ cD Lc2) hcot2 with ⟨B2, he2⟩ | ⟨he2, _, hy2, _, _⟩
            · rw [he2] at hz
              exact absurd (app_eq_z hz.symm).2 (by simp)
            · rw [he2] at hz
              exact hy2 hz.symm
      · -- the frame keeps the argument
        rw [he] at hstep
        rw [hstep] at hlast
        rcases Nat.eq_or_lt_of_le hcDr with heq | hlt
        · exfalso
          rw [heq, hro] at hsy
          have hyb : br = y1 := (T.psi.inj hsy).2.1
          have hc := hHD.cb
          rw [hyb, ← cof_last_g, hlast, hcΩ] at hc
          cases hc
        · exact ih cD (by omega) hlt hDc s1 y1 hsy hlast

/-- **`QnWitV` from `QnUpgR`.** -/
theorem qnWitV_of_upgR {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z)
    (hU : QnUpgR M ρ (r + L) r) (ζ : T) : QnWitV M ρ r (ρ.v r) ζ := by
  intro c i m s y a hc hdc hi hdi hbs hm hAcm ho hsp hla hns hO hl ha hW hV hlt
  have hlast : M.length - 1 = r + L := by omega
  rw [hlast] at hc hdc hi hdi
  have hir := cand_before C hlen h1 hx2 hqr hro hi hdi hW
  have hcr : c < r := by
    have h3 := hAcm.le
    have h4 := par_lt M 0 i m hm
    omega
  have hla' : last y = psi (ρ.o r) z z := by rw [hla, ha, hW]
  exact wit_core C hlen h1 hx2 hqr hro hU hi hdi hbs hW (r - c) c le_rfl hcr hdc s y ho hla'

/-- The final bundle of this run: `QnRes3V3` with `witv` and `kids` replaced by `QnUpgR`. -/
structure QnRes5V3 (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) (r L d0 : Nat) (br : T) : Prop where
  upgR : QnUpgR M ρ (r + L) r
  vlt : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → vOpt ρ (par M 1 i) < ρ.o r
  window : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i →
      ∀ q ∈ summands (vOpt ρ (par M 1 i)), ¬ q < fsD (ρ.o r) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) → q < ρ.o r →
        Lhd z q (ρ.o r)
  rest : WfQnA15.ResT1Bv M r L d0 ρ (ρ.v r) br ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)))
  carry : (∃ i, BadSet M (r + L) ρ r ((drop1 M (r + L) rk).o r) i) →
    StepT1Carry M r L d0 ρ (ρ.v r) br ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)))

/-- The narrowed residual at every actual `t = 1`, `q ≠ r` frame. -/
def HQNRes5V3 : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → ∀ r L, r + L + 1 = M.length → 0 < L →
    par M 1 (r + L) = some r → entry M 2 (r + L) = 0 → par M 0 (r + L) ≠ some r →
      ∀ br, ρ.o r = psi (ρ.v r) br z →
        QnRes5V3 M ρ rk r L (entry M 0 (r + L) - entry M 0 r) br

/-- **`HQNInputsV3` from the frame lemma and `HQNRes5V3`.** -/
theorem hQN_of_res5 (hF : HFrameV3) (h : HQNRes5V3) : HQNInputsV3 :=
  hQN_of_res3 hF (fun M ρ rk C r L hlen hL h1 hx2 hqr br hro =>
    let F := h M ρ rk C r L hlen hL h1 hx2 hqr br hro
    ⟨fun _ => qnWitV_of_upgR C hlen h1 hx2 hqr hro F.upgR _, F.vlt,
      fun _ _ hB => kids_of_upgR C hlen h1 hx2 hqr hro F.upgR hB, F.window, F.rest, F.carry⟩)

/-- Without bad calls at the seed the field `rest` is vacuous: the closure is empty at every level. -/
theorem rest_clean {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L d0 : Nat}
    (hlen : r + L + 1 = M.length) (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z)
    (hclean : ∀ i, ¬ BadSet M (r + L) ρ r ((drop1 M (r + L) rk).o r) i) :
    WfQnA15.ResT1Bv M r L d0 ρ (ρ.v r) br ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2))) := by
  intro n _ ρP σ _ _ _ _ _ _
  have hcl : ∀ i, ¬ BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)) i :=
    fun i hB => hclean i (bad_seed C hlen h1 hx2 hqr hro hB)
  refine ⟨?_, ?_, ?_⟩
  · intro i Lc c _ hd
    exact absurd hd (depXB_none hcl)
  · intro i Lc c s y y' _ hd
    exact absurd hd (depXB_none hcl)
  · intro i _ hd
    exact absurd hd (depXB_none hcl)

/-- The fields that are asked only when there is a bad call at the seed. -/
structure QnBadRes (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) (r L d0 : Nat) (br : T) : Prop where
  vlt : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → vOpt ρ (par M 1 i) < ρ.o r
  window : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i →
      ∀ q ∈ summands (vOpt ρ (par M 1 i)), ¬ q < fsD (ρ.o r) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) → q < ρ.o r →
        Lhd z q (ρ.o r)
  rest : WfQnA15.ResT1Bv M r L d0 ρ (ρ.v r) br ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)))
  carry : StepT1Carry M r L d0 ρ (ρ.v r) br ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)))

/-- **The final bundle of this run.**  `upgR`: asked only when some `v` call of `D` has the bump term `o(r)`.
`bad`: asked only when there is a bad call at the seed. -/
structure QnRes6V3 (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) (r L d0 : Nat) (br : T) : Prop where
  upgR : (∃ i, i < r + L ∧ DepX M (r + L) false i ∧ bumpW M ρ i = ρ.o r) → QnUpgR M ρ (r + L) r
  bad : (∃ i, BadSet M (r + L) ρ r ((drop1 M (r + L) rk).o r) i) → QnBadRes M ρ rk r L d0 br

/-- The narrowed residual at every actual `t = 1`, `q ≠ r` frame. -/
def HQNRes6V3 : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → ∀ r L, r + L + 1 = M.length → 0 < L →
    par M 1 (r + L) = some r → entry M 2 (r + L) = 0 → par M 0 (r + L) ≠ some r →
      ∀ br, ρ.o r = psi (ρ.v r) br z →
        QnRes6V3 M ρ rk r L (entry M 0 (r + L) - entry M 0 r) br

/-- **`HQNInputsV3` from the frame lemma and `HQNRes6V3`.** -/
theorem hQN_of_res6 (hF : HFrameV3) (h : HQNRes6V3) : HQNInputsV3 := by
  apply hQN_of_res3 hF
  intro M ρ rk C r L hlen hL h1 hx2 hqr br hro
  have F := h M ρ rk C r L hlen hL h1 hx2 hqr br hro
  have hlast : M.length - 1 = r + L := by omega
  have hwit : ∀ m, QnWitV M ρ r (ρ.v r) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) := by
    intro m c i mm s y a hc hdc hi hdi hbs hm hA ho hsp hla hns hO hl ha hW hV hlt
    have hU := F.upgR ⟨i, by omega, by rw [← hlast]; exact hdi, hW⟩
    exact qnWitV_of_upgR C hlen h1 hx2 hqr hro hU _ c i mm s y a hc hdc hi hdi hbs hm hA ho hsp hla hns hO hl
      ha hW hV hlt
  have hkids : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i →
      ∀ j ∈ children M i, col M j = bump M i → ∀ k ∈ children M j, DepX M (r + L) true k → r ≤ k :=
    fun _ i hB => kids_of_upgR C hlen h1 hx2 hqr hro (F.upgR ⟨i, hB.1, hB.2.1, hB.2.2.2.2.2.1⟩) hB
  by_cases hc : ∃ i, BadSet M (r + L) ρ r ((drop1 M (r + L) rk).o r) i
  · have Bd := F.bad hc
    exact ⟨hwit, Bd.vlt, hkids, Bd.window, Bd.rest, fun _ => Bd.carry⟩
  · have hclean : ∀ i, ¬ BadSet M (r + L) ρ r ((drop1 M (r + L) rk).o r) i := fun i hi => hc ⟨i, hi⟩
    exact ⟨hwit, fun _ i hB => absurd (bad_seed C hlen h1 hx2 hqr hro hB) (hclean i), hkids,
      fun _ i hB => absurd (bad_seed C hlen h1 hx2 hqr hro hB) (hclean i),
      rest_clean C hlen h1 hx2 hqr hro hclean, fun hex => absurd hex hc⟩

#print axioms rest_clean
#print axioms hQN_of_res6
#print axioms wit_core
#print axioms qnWitV_of_upgR
#print axioms hQN_of_res5
#print axioms upg_chain_bump
#print axioms allGe_of_cof_big
#print axioms cand_kid_o
#print axioms o_eq_parent
#print axioms wcand_grand
#print axioms kids_of_upgR
#print axioms wcand_unique

end Ytosk.AT1
