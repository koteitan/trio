/-
**The drop of a C1 matrix is strong** (2026-12-11).

Case C1: `x = r + L` the last column, `r = P_2(x)`, `q = P_0(x) ≠ r`, `q` not the last counted child of `r`,
`upg M (x − 1) = none`; `T = M.take x` with a valuation `τ`.  Seed the closure `D = DepS M {v(q)}` with `v(q)` alone
(not `o(r)` as in `t2_qn_take`): `q` is not counted at `r`, so `o(r)` is an ordinary call of `D`.  Then the engine
`deps_lhd_gen` gives `◁` at every call of `D` before `x` (`c1_drop_dep`), and the calls off `D` keep their values
(`t2_off_gen`), so `v_T(i) ⊴ v_M(i)` and `o_T(i) ⊴ o_M(i)` at every column `i < x` (`c1_drop_strong`).

The shape of `D` is that of `V3T2DS` (`vsh_S`, `uncnt_of_depvS`, and `os_S'`: `os_S` with its condition on `x` only at
counted children, which holds at `r` because `q` is not counted there).  The seed is `v_T(q) ◁ v_M(q)`
(`t2_qn_take_vq`).  The absorption `AbsWN` of the drop is proved at `q` (`bumpW_T(q) = ω^S`, `bumpW_M(q) = ω^(S+1)`,
so a summand in between is `ω^S ◁ ω^(S+1)`) and stays a hypothesis at the other columns (`C1AbsW`): the drop inputs
give it only with a weak alternative at columns without counted children (`BumpAbsCB2`).  With it the field of `nn`
about `v(b)` is dropped from the chain (`ArgChZ2`, `argZ_of_Z2`): top theorems `translation_order_res83`,
`translation_surj_res93`.
-/
import Ytosk.V3C1ArgZ

namespace Ytosk

open T

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- The seed `v(q)`. -/
def SVq (q : Nat) : Bool → Nat → Prop := fun b i => b = false ∧ i = q

section
variable {M : Mat} {x : Nat} (hx : x + 1 = M.length)
  (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
  (hXu : ∀ i, upg M i ≠ some x) {S : Bool → Nat → Prop}
  (hSC : ∀ b i, S b i → ChgX M x b i) (hSA : ∀ b i, S b i → Anc0 M i x ∧ i < x)
include hx hR0 hZ2 hSD hZ1 hUAT hUAB hXu hSC hSA

/-- **`os_S` with the condition on `x` only at counted children.** -/
theorem os_S' {i : Nat} (hi : i < x) (hns : ¬ S true i) (hD : DepS M S true i) (hv : ¬ DepS M S false i)
    (hnx : ∀ d ∈ children M i, Counted M i d → x ∉ children M d) :
    ∃ Lp c R, children M i = Lp ++ c :: R ∧ Counted M i c ∧ DepS M S true c ∧
      (∀ d ∈ R, ¬ Counted M i d) ∧ (∀ d ∈ Lp, Counted M i d → ¬ DepS M S true d) := by
  cases hD with
  | seed h => exact absurd h hns
  | ov h => exact absurd h hv
  | @ochild _ c hc hcb hcu hdc =>
    obtain ⟨L, R, hLR⟩ := List.append_of_mem hc
    obtain ⟨hL, hR⟩ := sib_order (children_sorted M i) hLR
    refine ⟨L, c, R, hLR, ⟨hcb, hcu⟩, hdc, fun d hd hcnt => ?_, fun d hd hcnt hdD => ?_⟩
    · have hdM : d ∈ children M i := by rw [hLR]; simp [hd]
      exact p1_depS hx hR0 hZ2 hSD hZ1 hUAT hUAB hXu hSC hSA hi hc hdM (hR d hd) hdc hcnt (hnx d hdM hcnt)
    · have hdM : d ∈ children M i := by rw [hLR]; simp [hd]
      exact p1_depS hx hR0 hZ2 hSD hZ1 hUAT hUAB hXu hSC hSA hi hdM hc (hL d hd) hdD ⟨hcb, hcu⟩
        (hnx c hc ⟨hcb, hcu⟩)
end

/-- **`q` is not counted at `r`** in case C1 (it is the last child of `r`). -/
theorem c1_q_uncounted {M : Mat} {r L q : Nat} (hlen : r + L + 1 = M.length)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hpq : par M 0 q = some r)
    (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q]) : ¬ Counted M r q := by
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrq : r < q := par_lt M 0 _ _ hpq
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
  have hsplit := split_last_max _ _ (children_sorted M r) hqM hmax
  intro hc
  apply hncl
  refine ⟨((children M r).filter (fun d => decide (d < q))).filter (fun d => decide (Counted M r d)), ?_⟩
  unfold CL; rw [hsplit, List.filter_append]; simp [hc]

/-- **The drop of a C1 matrix**: `◁` at every call of `D = DepS M {v(q)}` before `x`, and the calls off `D` keep
their values. -/
theorem c1_drop_dep {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS0 : M ≠ SRO)
    (I : Inv3W M ρ rk) {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r)
    (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q]) (hun : upg M (r + L - 1) = none)
    {τ : Valn} (hτ : Cons (M.take (r + L)) τ) (hG' : Good3 (M.take (r + L)) τ)
    (hRk' : Rk (M.take (r + L)) rk)
    (hAbs : ∀ i, i < r + L → i ≠ q → DepS M (SVq q) false i → entry M 1 i ≠ 0 → entry M 2 i ≠ 0 →
      WfAbsW.AbsAt M (M.take (r + L)) ρ τ i) :
    (∀ b i, DepS M (SVq q) b i → i < r + L → Lhd z (valB τ b i) (valB ρ b i)) ∧
    (∀ i, i < r + L → (¬ DepS M (SVq q) true i → τ.o i = ρ.o i) ∧
      (¬ DepS M (SVq q) false i → τ.v i = ρ.v i)) := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS0
  have hpq0 : par M 0 q = some r := par0_q_t2 hM hS0 I hlen hr hq hqr
  have hnq : ¬ Counted M r q := c1_q_uncounted hlen hq hqr hpq0 hncl
  have hCLr : CL M r = CL (M.take (r + L)) r := cl_C hM hS0 I hlen hr hq hqr hncl hun
  have hrq0 : r < q := par_lt M 0 _ _ hpq0
  obtain ⟨qp, rfl⟩ : ∃ qp, q = r + qp := ⟨q - r, by omega⟩
  have hqp : 0 < qp := by omega
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  have hx : r + L + 1 = M.length := hlen
  have hqx : r + qp < r + L := par_lt M 0 _ _ hq
  have hqM : r + qp < M.length := by omega
  have hlT : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  obtain ⟨Txb, Tqb, Te2pq, Tclq, Tclpq⟩ := t2_qn_struct hX hJ hlen hr hq hqp hpq0
  obtain ⟨Tp1, TqL, -⟩ := qn_shapes hlen hA hq hqp Txb I.be I.r0p I.z2 I.sd I.z1 I.uat I.uab I.r12 hpq0 Tqb
  have hXu := upg_not_x' hlen hA hq hqp Txb I.be
  have hxq : r + L ∈ children M (r + qp) := mem_children_iff.mpr ⟨by omega, hq⟩
  have he2q : entry M 2 (r + qp) = 1 := I.be _ _ hxq Txb
  have he1q : entry M 1 (r + qp) ≠ 0 := by
    have h1 : entry M 1 (r + L) = entry M 1 (r + qp) :=
      e1_of_col (show col M (r + L) = (entry M 0 (r + qp) + 1, entry M 1 (r + qp), 1) from Txb)
    intro h0; rw [← h1] at h0; have := I.r12 _ h0
    have := e2_of_col (show col M (r + L) = (entry M 0 (r + qp) + 1, entry M 1 (r + qp), 1) from Txb)
    omega
  have hAq : Anc0 M (r + qp) (r + L) := Anc0.step hq (Anc0.refl _)
  have hSC : ∀ b i, SVq (r + qp) b i → ChgX M (r + L) b i := by
    rintro b i ⟨rfl, rfl⟩; exact ChgX.snb he1q (by omega) hxq Txb
  have hSA : ∀ b i, SVq (r + qp) b i → Anc0 M i (r + L) ∧ i < r + L := by
    rintro b i ⟨rfl, rfl⟩; exact ⟨hAq, hqx⟩
  -- the shape of `D` in `M`
  have hDvNil : ∀ c, c < r + L → DepS M (SVq (r + qp)) false c → CL M c = [] := by
    intro c hc hd
    unfold CL; rw [List.filter_eq_nil_iff]
    intro d hdc hcnt
    apply uncnt_of_depvS hx I.r0p I.z2 I.sd I.z1 I.uat I.uab hXu hSC hSA hc hd hdc _ (of_decide_eq_true hcnt)
    intro hxc hcx
    have hcq : c = r + qp := by
      have := (mem_children_iff.mp hxc).2; rw [hq] at this; exact (Option.some.inj this).symm
    rw [hcq] at hcx; exact hcx.1 Txb
  have hOS : ∀ i, i < r + L → DepS M (SVq (r + qp)) true i → ¬ DepS M (SVq (r + qp)) false i →
      ∃ Lp c R, children M i = Lp ++ c :: R ∧ Counted M i c ∧ DepS M (SVq (r + qp)) true c ∧
        (∀ d ∈ R, ¬ Counted M i d) ∧ (∀ d ∈ Lp, Counted M i d → ¬ DepS M (SVq (r + qp)) true d) := by
    intro i hi hD hv
    apply os_S' hx I.r0p I.z2 I.sd I.z1 I.uat I.uab hXu hSC hSA hi (fun h => by cases h.1) hD hv
    intro d hd hcnt hxd
    have hdq : d = r + qp := by
      have := (mem_children_iff.mp hxd).2; rw [hq] at this; exact (Option.some.inj this).symm
    have hir : i = r := by
      have := (mem_children_iff.mp hd).2; rw [hdq, hpq0] at this; exact (Option.some.inj this).symm
    rw [hdq, hir] at hcnt; exact hnq hcnt
  have hVSh := fun i (hi : i < r + L) hns hD =>
    vsh_S hx I.r0p I.z2 I.sd I.z1 I.uat I.uab hXu hSC hSA (i := i) hi hns hD
  -- `M.take x` against `M`
  have hcolN : ∀ i, i < r + L → col (M.take (r + L)) i = col M i := fun i hi => col_take M hi
  have hbumpN : ∀ i, i < r + L → bump (M.take (r + L)) i = bump M i := fun i hi => bump_take M hi
  have hchN : ∀ i, i < r + L → i ≠ r + qp → children (M.take (r + L)) i = children M i := by
    intro i _ hiq
    rw [children_take, children_filter_x hlen (fun h => hiq (by
      have h' := (mem_children_iff.mp h).2; rw [hq] at h'; exact (Option.some.inj h').symm))]
  have hupgN : ∀ i, i < r + L → upg (M.take (r + L)) i = upg M i := by
    intro i hi
    rcases Nat.lt_or_ge (i + 1) (r + L) with h | h
    · exact upg_take M h
    · rw [show i = r + L - 1 by omega, upg_take_last M (by omega) (by omega), hun]
  have hxc : ∀ i c, c ∈ children M i → r + L ≤ c → c = r + L ∧ i = r + qp := by
    intro i c hc hcx
    have := (mem_children hc).2
    have hcx' : c = r + L := by omega
    refine ⟨hcx', ?_⟩
    have h' := (mem_children_iff.mp hc).2; rw [hcx', hq] at h'; exact (Option.some.inj h').symm
  have hcntS : ∀ i c, i < r + L → c ∈ children M i → c < r + L →
      (Counted (M.take (r + L)) i c ↔ Counted M i c) := by
    intro i c hi hc hcx
    by_cases hir : i = r
    · subst hir
      have hcT : c ∈ children (M.take i) i ∨ True := Or.inr trivial
      have hcN : c ∈ children (M.take (i + L)) i := by
        rw [children_take, List.mem_filter]; exact ⟨hc, by simpa using hcx⟩
      constructor
      · intro h
        have hmem : c ∈ CL (M.take (i + L)) i := by unfold CL; rw [List.mem_filter]; exact ⟨hcN, by simpa using h⟩
        rw [← hCLr] at hmem; unfold CL at hmem; rw [List.mem_filter] at hmem; simpa using hmem.2
      · intro h
        have hmem : c ∈ CL M i := by unfold CL; rw [List.mem_filter]; exact ⟨hc, by simpa using h⟩
        rw [hCLr] at hmem; unfold CL at hmem; rw [List.mem_filter] at hmem; simpa using hmem.2
    · by_contra h
      rcases cnt_change hlen hi hcx h with h' | h'
      · apply hir
        have hc' := (mem_children_iff.mp h').2; rw [hq] at hc'
        have hcq : c = r + qp := (Option.some.inj hc').symm
        have h'' := (mem_children_iff.mp hc).2; rw [hcq, hpq0] at h''; exact (Option.some.inj h'').symm
      · rw [hun] at h'; cases h'
  have hoff := t2_off_gen (S := SVq (r + qp)) (bnd := r + L) (p := r + qp) I.cons hτ hRk' (by omega)
    (by rw [hlT]) (fun i hi hiq => hchN i hi hiq) (DepS.ov (DepS.seed ⟨rfl, rfl⟩))
    (Or.inr (DepS.seed ⟨rfl, rfl⟩))
    (fun i hq' hb => by have h' := (mem_children_iff.mp hq').2; rw [hpq0] at h'; cases h'; exact Tqb hb)
    (fun y i hi => entry_take M y hi) (fun i hi => par_take M 1 i hi)
    (fun i hi _ => hupgN i hi)
    (fun i c hi _ hc hcx => hcntS i c hi hc hcx)
    (fun i c hi hc hcx => by obtain ⟨_, rfl⟩ := hxc i c hc hcx; exact DepS.ov (DepS.seed ⟨rfl, rfl⟩))
    (fun i k hi hk hkx => by
      have := upg_lt (show i < M.length by omega) hk
      exact absurd (show k = r + L by omega ▸ hk) (hXu i))
    (fun i j hi hj hjx _ => by have := (mem_children hj).2; rw [hlT] at this; omega)
    (fun i j hi hj hjx _ => by obtain ⟨_, rfl⟩ := hxc i j hj hjx; exact DepS.seed ⟨rfl, rfl⟩)
    (fun i j k hi hj hjx hjb hk hkx => by
      obtain ⟨_, rfl⟩ := hxc j k hk hkx
      have h' := (mem_children_iff.mp hj).2; rw [hpq0] at h'; cases h'
      exact absurd hjb Tqb)
  -- the absorption at `q`: `bumpW_T(q) = ω^S`, `bumpW_M(q) = ω^(S+1)`, and a summand in between is `ω^S`
  have hAbsF : AbsWN M (M.take (r + L)) (r + L) ρ τ := by
    intro i hi h1 h2
    by_cases hiq : i = r + qp
    · rw [hiq]
      intro s hs _ hnT hltM
      have hcqM : children M (r + qp) =
          (children M (r + qp)).filter (fun d => decide (d < r + L)) ++ [r + L] :=
        split_last_max _ _ (children_sorted M _) hxq (fun d hd => by have := (mem_children hd).2; omega)
      have hcqT : children (M.take (r + L)) (r + qp) =
          (children M (r + qp)).filter (fun d => decide (d < r + L)) := children_take M _ _
      have hbL : ∀ d ∈ (children M (r + qp)).filter (fun d => decide (d < r + L)),
          bumpTerm (M.take (r + L)) τ (r + qp) d = bumpTerm M ρ (r + qp) d := by
        intro d hd
        have hdx : d < r + L := by have := (List.mem_filter.mp hd).2; simpa using this
        have hdM : d ∈ children M (r + qp) := (List.mem_filter.mp hd).1
        have hqd : r + qp < d := (mem_children hdM).1
        apply bumpTerm_eq_of
        · rw [hcolN d hdx, hbumpN _ hqx]
        · intro hb
          rw [hchN d hdx (by omega)]
          apply List.map_congr_left
          intro e he
          have hex : e < r + L := by
            have hel := (mem_children he).2
            by_contra h'
            have hex' : e = r + L := by omega
            have h'' := (mem_children_iff.mp he).2
            rw [hex', hq] at h''
            have : d = r + qp := (Option.some.inj h'').symm
            omega
          exact (hoff e hex).1 (fun hD => nodep_below_q hx I.r0p I.z2 I.sd I.z1 I.uat I.uab hXu hSC hSA hq hdM hdx
            hD (Anc0.step (mem_children_iff.mp he).2 (Anc0.refl d)))
      have hbx : bumpTerm M ρ (r + qp) (r + L) = one := by
        unfold bumpTerm; rw [if_pos Txb, children_last_nil hlen]; exact omega_z
      have hPot : ∀ t ∈ one :: ((children M (r + qp)).filter (fun d => decide (d < r + L))).map
          (bumpTerm M ρ (r + qp)), isOT t = true := fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht
        · rfl
        · obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht; exact isOT_bumpTerm I.good _ d
      set Sp := sumN (one :: ((children M (r + qp)).filter (fun d => decide (d < r + L))).map
        (bumpTerm M ρ (r + qp))) with hSp
      have hSot : isOT Sp = true := isOT_sumN _ hPot
      have hWM : bumpW M ρ (r + qp) = omega (succ Sp) := by
        unfold bumpW
        rw [hcqM, List.map_append, List.map_singleton, hbx, ← List.cons_append, sumN_snoc,
          add_one_eq_succ hSot, sf_ot (isOT_succ hSot)]
      have hWT : bumpW (M.take (r + L)) τ (r + qp) = omega Sp := by
        unfold bumpW; rw [hcqT, List.map_congr_left hbL]
      rw [hWM] at hltM ⊢; rw [hWT] at hnT
      have hl := lhd_omega_succ hSot
      obtain ⟨s0, b', h1', h2'⟩ := omega_succ_form hSot
      rw [h1'] at hnT
      rw [show succ Sp = app Sp one from rfl, h2'] at hltM ⊢
      have := single_between (mem_summands hs) hnT hltM
      rw [this, ← h1', ← h2']; exact hl
    · by_cases hDi : DepS M (SVq (r + qp)) false i
      · exact hAbs i hi hiq hDi h1 h2
      · -- off `D` the bump terms agree, so the premise is empty
        intro s _ _ hnT hltM
        exfalso; apply hnT
        have hbW : bumpW (M.take (r + L)) τ i = bumpW M ρ i := by
          unfold bumpW
          rw [hchN i hi hiq]
          congr 3
          apply List.map_congr_left
          intro d hd
          have hdM := hd
          have hpd : par M 0 d = some i := (mem_children_iff.mp hd).2
          have hdx : d < r + L := by
            have := (mem_children hd).2
            by_contra h'
            have hdx' : d = r + L := by omega
            rw [hdx', hq] at hpd
            exact hiq (Option.some.inj hpd).symm
          apply bumpTerm_eq_of
          · rw [hcolN d hdx, hbumpN i hi]
          · intro hb
            have hdq : d ≠ r + qp := by
              intro hdq; rw [hdq] at hb hpd
              rw [hpq0] at hpd
              have hir : i = r := (Option.some.inj hpd).symm
              rw [hir] at hb; exact Tqb hb
            rw [hchN d hdx hdq]
            apply List.map_congr_left
            intro e he
            have hex : e < r + L := by
              have := (mem_children he).2
              by_contra h'
              have hex' : e = r + L := by omega
              have h'' := (mem_children_iff.mp he).2
              rw [hex', hq] at h''
              exact hdq (Option.some.inj h'').symm
            exact (hoff e hex).1 (fun hDe => hDi (DepS.vbump h1 h2 hdM hb he hDe))
        rw [hbW]; exact hltM
  refine ⟨?_, hoff⟩
  apply deps_lhd_gen (S := SVq (r + qp)) (bnd := r + L) I.cons I.good hτ hG' I.rank (by omega) (by rw [hlT])
    I.fc I.vs I.td I.kd hoff
  · -- the seed `v(q)`
    rintro b i ⟨rfl, rfl⟩ _ _ _
    exact t2_qn_take_vq hlen (by omega) hA hq (by omega) Txb I.be I.z2 I.uat I.r12 hpq0 Tqb hun Tp1 TqL
      I.cons I.good hτ hRk'
  · exact hDvNil
  · intro c hc hcl
    unfold CL at hcl ⊢
    rw [List.filter_eq_nil_iff] at hcl ⊢
    intro d hd hcnt
    have hdM : d ∈ children M c := by rw [children_take] at hd; exact (List.mem_filter.mp hd).1
    have hdx : d < r + L := by
      rw [children_take] at hd; simpa using (List.mem_filter.mp hd).2
    exact hcl d hdM (by simpa using (hcntS c d hc hdM hdx).mp (by simpa using hcnt))
  · intro i hi _ hD hv
    obtain ⟨Lp, c, R, hch', hcnt', hdc, hR, hL⟩ := hOS i hi hD hv
    have hiq : i ≠ r + qp := by rintro rfl; exact hv (DepS.seed ⟨rfl, rfl⟩)
    have hcM : c ∈ children M i := by rw [hch']; simp
    have hall : ∀ d ∈ children M i, d < r + L := by
      intro d hd
      by_contra h'
      exact hiq (hxc i d hd (by omega)).2
    have hclM : CL M i = Lp.filter (fun d => decide (Counted M i d)) ++ [c] := by
      unfold CL
      rw [hch', List.filter_append, List.filter_cons, if_pos (by simpa using hcnt')]
      have : R.filter (fun d => decide (Counted M i d)) = [] := by
        rw [List.filter_eq_nil_iff]; intro d hd; simpa using hR d hd
      rw [this]
    have hclN : CL (M.take (r + L)) i = CL M i := by
      unfold CL
      rw [hchN i hi hiq]
      apply List.filter_congr
      intro d hd
      simp only [hcntS i d hi hd (hall d hd)]
    refine ⟨_, c, hclM, by rw [hclN, hclM], hdc, hall c hcM, fun d hd => ?_⟩
    have hd' := List.mem_filter.mp hd
    have hdM : d ∈ children M i := by rw [hch']; simp [hd'.1]
    exact ⟨hL d hd'.1 (by simpa using hd'.2), hall d hdM⟩
  · intro i hi hns hD
    obtain ⟨hpnd, hbsh⟩ := hVSh i hi hns hD
    have hiq : i ≠ r + qp := by rintro rfl; exact hns ⟨rfl, rfl⟩
    refine ⟨entry_take M 1 hi, entry_take M 2 hi, par_take M 1 i hi, hpnd, hupgN i hi,
      fun k hk _ => ?_, fun h2 => ?_⟩
    · have := upg_lt (show i < M.length by omega) hk
      by_contra h'
      exact hXu i (show k = r + L by omega ▸ hk)
    · obtain ⟨Lb, Kb, j, k, hchi, hjb, hchj, hKnd, hLnd⟩ := hbsh h2
      have hj : j ∈ children M i := by rw [hchi]; simp
      have hjx : j < r + L := by
        by_contra h'; exact hiq (hxc i j hj (by omega)).2
      have hjq : j ≠ r + qp := by
        rintro rfl
        have h' := (mem_children_iff.mp hj).2; rw [hpq0] at h'; cases h'
        exact Tqb hjb
      have hk : k ∈ children M j := by rw [hchj]; simp
      have hkx : k < r + L := by
        by_contra h'; exact hjq (hxc j k hk (by omega)).2
      have hKk : ∀ d ∈ Kb, d < k := (sib_order (children_sorted M j) (R := []) (by rw [hchj])).1
      have hLj : ∀ d ∈ Lb, d < j := (sib_order (children_sorted M i) (R := []) (by rw [hchi])).1
      refine ⟨Lb, Kb, j, k, hchi, by rw [hchN i hi hiq, hchi], hjb,
        by rw [hcolN j hjx, hbumpN i hi]; exact hjb, hchj,
        by rw [hchN j hjx hjq, hchj], hkx, entry_take M 1 hkx,
        fun d hd => ⟨hKnd d hd, by have := hKk d hd; omega⟩, hLnd, fun d hd => ?_⟩
      have hdj := hLj d hd
      have hdM : d ∈ children M i := by rw [hchi]; simp [hd]
      have hdq : d ≠ r + qp := by
        rintro rfl
        have h' := (mem_children_iff.mp hdM).2; rw [hpq0] at h'; cases h'
        exact h2 Te2pq
      apply bumpTerm_eq_of
      · rw [hcolN d (by omega), hbumpN i hi]
      · intro hdb
        rw [hchN d (by omega) hdq]
        apply List.map_congr_left
        intro e he'
        have hex : e < r + L := by
          by_contra h'; exact hdq (hxc d e he' (by omega)).2
        exact (hoff e hex).1 (hLnd d hd e he')
  · exact hAbsF

/-- **The drop of a C1 matrix is strong**: `v_T(i) ⊴ v_M(i)` and `o_T(i) ⊴ o_M(i)` at every column `i < x`. -/
theorem c1_drop_strong {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS0 : M ≠ SRO)
    (I : Inv3W M ρ rk) {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r)
    (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q]) (hun : upg M (r + L - 1) = none)
    {τ : Valn} (hτ : Cons (M.take (r + L)) τ) (hG' : Good3 (M.take (r + L)) τ)
    (hRk' : Rk (M.take (r + L)) rk)
    (hAbs : ∀ i, i < r + L → i ≠ q → DepS M (SVq q) false i → entry M 1 i ≠ 0 → entry M 2 i ≠ 0 →
      WfAbsW.AbsAt M (M.take (r + L)) ρ τ i) :
    ∀ i, i < r + L → LhdE (τ.v i) (ρ.v i) ∧ LhdE (τ.o i) (ρ.o i) := by
  obtain ⟨hdep, hoff⟩ := c1_drop_dep hM hS0 I hlen hr hq hqr hncl hun hτ hG' hRk' hAbs
  intro i hi
  constructor
  · by_cases hd : DepS M (SVq q) false i
    · exact Or.inr (hdep false i hd hi)
    · rw [(hoff i hi).2 hd]; exact Or.inl rfl
  · by_cases hd : DepS M (SVq q) true i
    · exact Or.inr (hdep true i hd hi)
    · rw [(hoff i hi).1 hd]; exact Or.inl rfl

end Ytosk

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

/-- **The chain of `C1ArgChZ` without the field of `nn` about `v(b)`**: the drop gives it (`c1_drop_strong`). -/
inductive ArgChZ2 (N M : Mat) (τ ρ : Valn) : Nat → Prop
  | nil {c : Nat} : CL M c = [] → ArgChZ2 N M τ ρ c
  | nn {c b : Nat} {pre : List Nat} : CL M c = pre ++ [b] →
      ¬ ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) →
      (τ.v b = ρ.v b ∨ par M 1 b = some c ∨ (entry M 2 b = 0 ∧ ∀ k, upg M b = some k → ρ.v k ≤ ρ.v c)) →
      ArgChZ2 N M τ ρ c
  | tt {c b : Nat} {pre : List Nat} : CL M c = pre ++ [b] →
      ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) →
      (pre ≠ [] → (∀ g ∈ summands (argT N τ b), ¬ g < psi (succ (ρ.v b)) z z) →
        (∀ g ∈ summands (argT M ρ b), ¬ g < psi (succ (ρ.v b)) z z) →
        lt (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (argT N τ b) = true) →
      ArgChZ2 N M τ ρ b → ArgChZ2 N M τ ρ c

/-- **`ArgChZ` from `ArgChZ2`** when `v_T ⊴ v_M` before `x`: the chain never reaches `q` (it is not counted at `r`)
nor `x`. -/
theorem argZ_of_Z2 {M N : Mat} {τ ρ : Valn} {r L q : Nat} (hlen : r + L + 1 = M.length)
    (hq : par M 0 (r + L) = some q) (hpq0 : par M 0 q = some r) (hnq : ¬ Counted M r q)
    (hv : ∀ b, b < r + L → LhdE (τ.v b) (ρ.v b)) :
    ∀ {c : Nat}, ArgChZ2 N M τ ρ c → c ≠ q → ArgChZ N M τ ρ q c := by
  have hmem : ∀ {c b : Nat} {pre : List Nat}, CL M c = pre ++ [b] → b ∈ children M c ∧ Counted M c b := by
    intro c b pre h
    have hb : b ∈ CL M c := by rw [h]; simp
    unfold CL at hb; rw [List.mem_filter] at hb; exact ⟨hb.1, by simpa using hb.2⟩
  intro c h
  induction h with
  | nil h => intro _; exact ArgChZ.nil h
  | @nn c b pre hM' hn hlev =>
    intro hcq
    obtain ⟨hbc, -⟩ := hmem hM'
    have hb : b < r + L := by
      have hbl := (mem_children hbc).2
      have hbx : b ≠ r + L := by
        rintro rfl
        have := (mem_children_iff.mp hbc).2; rw [hq] at this; exact hcq (Option.some.inj this).symm
      omega
    exact ArgChZ.nn hM' (fun _ => Or.inr (hv b hb)) hn hlev
  | @tt c b pre hM' ht hF3 _ ih =>
    intro hcq
    obtain ⟨hbc, hcnt⟩ := hmem hM'
    have hbq : b ≠ q := by
      rintro rfl
      have := (mem_children_iff.mp hbc).2; rw [hpq0] at this; cases this
      exact hnq hcnt
    exact ArgChZ.tt hM' ht hF3 (ih hbq)

/-- **Residual (t2, C1), about `M` and `M.take x`:** the chain of `C1ArgChZ` without the field about `v(b)`. -/
def C1ArgChZ2 (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ArgChZ2 (M.take (r + L)) M τ ρ r

/-- **Residual (t2, C1):** the absorption of the drop `M.take x` (`AbsWN`, the hypothesis of `deps_lhd_gen`) at the
columns of `D = DepS M {v(q)}` other than `q` (at `q` it is proved in `c1_drop_dep`, and off `D` the bump terms agree). -/
def C1AbsW (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ∀ i, i < r + L → i ≠ q → DepS M (SVq q) false i →
      entry M 1 i ≠ 0 → entry M 2 i ≠ 0 → WfAbsW.AbsAt M (M.take (r + L)) ρ τ i

/-- **`C1ArgChZ` from `C1ArgChZ2` and `C1AbsW`** (`c1_drop_strong`, `argZ_of_Z2`). -/
theorem c1ArgChZ_of_Z2 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) (h : C1ArgChZ2 M ρ)
    (ha : C1AbsW M ρ) : C1ArgChZ M ρ := by
  intro r L hlen hr q hq hqr hncl hun τ hτ
  have I := coreW C.S C.I
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hx : r + L + 1 = M.length := hlen
  obtain ⟨hC1, hR1, hG1, -⟩ := t2_drop_ctxV3 I (C.drop (by omega)) hx
  have hG' : Good3 (M.take (r + L)) τ := good3_congr hG1 (agree_of_cons hC1 hτ hR1)
  have hstr := c1_drop_strong C.std C.ne I hlen hr hq hqr hncl hun hτ hG' hR1
    (ha r L hlen hr q hq hqr hncl hun τ hτ)
  have hpq0 := par0_q_t2 C.std C.ne I hlen hr hq hqr
  exact argZ_of_Z2 hlen hq hpq0 (c1_q_uncounted hlen hq hqr hpq0 hncl) (fun b hb => (hstr b hb).1)
    (h r L hlen hr q hq hqr hncl hun τ hτ) (Ne.symm hqr)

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
    (hC2PathR15 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR15 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hChZ2 : T2AtV3 (fun M ρ => ACpF.C1ArgChZ2 M ρ))
    (hAbsC1 : T2AtV3 (fun M ρ => ACpF.C1AbsW M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL hChZ2 hAbsC1 hLast2 hCopy hKG3

/-- **The top theorem with `C1ArgChZ2` and `C1AbsW`** (2026-12-11): `translation_order_res82` with `C1ArgChZ` from
the chain without its field about `v(b)` and the absorption of the drop (`c1ArgChZ_of_Z2`). -/
theorem translation_order_res83
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res82 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChZ_of_Z2 C (hChZ2 M ρ rk C hz h2) (hAbsC1 M ρ rk C hz h2))
    hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res93
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res92 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChZ_of_Z2 C (hChZ2 M ρ rk C hz h2) (hAbsC1 M ρ rk C hz h2))
    hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.V3Main.SeedPF.translation_order_res83
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res93
