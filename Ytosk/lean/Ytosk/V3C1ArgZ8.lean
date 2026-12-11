/-
**The C1 chain asks the level field only where `b` upgrades to `b + 1` inside `D`** (2026-12-11).

`D = DepS M {v(q)}`.  Off `D` the values of `M.take x` and `M` agree (`c1_off`: the part of `c1_drop_dep` that does not
use the absorption `C1AbsW`).  A column `b < x` of `D(false)` with row 2 equal to `0` other than `q` enters `D` by
`vupg` (`vpar` is excluded by `vsh_S`, `vbump` needs row 2 nonzero), and its target `k` is `q` or `b + 1`
(`c1_depv_e2zero`): a target `k ≠ q` in `D(false)` has row 2 nonzero, so its last child is a bump child (`vsh_S`) and
`k` is topped, while `UAT` makes every target other than `b + 1` untopped.  At the target `q`, `P_1(b) = P_1(q) = r`.
So the chain `ArgChZ8` asks the level field only where row 2 of `b` is `0`, `upg b = b + 1` and `v(b + 1)` is in `D`.
Top theorems `translation_order_res88`, `translation_surj_res98`.
-/
import Ytosk.V3C1ArgZ7

namespace Ytosk

open T

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **Off `D` the values of `M.take x` and `M` agree** in case C1 (`c1_drop_dep` without the absorption). -/
theorem c1_off {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS0 : M ≠ SRO)
    (I : Inv3W M ρ rk) {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r)
    (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q]) (hun : upg M (r + L - 1) = none)
    {τ : Valn} (hτ : Cons (M.take (r + L)) τ) (hRk' : Rk (M.take (r + L)) rk) :
    ∀ i, i < r + L → (¬ DepS M (SVq q) true i → τ.o i = ρ.o i) ∧ (¬ DepS M (SVq q) false i → τ.v i = ρ.v i) := by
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
  exact hoff

/-- **A column of `D(false)` with row 2 equal to `0`** other than `q` upgrades to `q` or to `b + 1` in `D`. -/
theorem c1_depv_e2zero {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS0 : M ≠ SRO)
    (I : Inv3W M ρ rk) {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) {b : Nat} (hb : b < r + L) (hbq : b ≠ q)
    (h2 : entry M 2 b = 0) (hD : DepS M (SVq q) false b) :
    upg M b = some q ∨ (upg M b = some (b + 1) ∧ DepS M (SVq q) false (b + 1)) := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS0
  have hpq0 : par M 0 q = some r := par0_q_t2 hM hS0 I hlen hr hq hqr
  have hrq0 : r < q := par_lt M 0 _ _ hpq0
  obtain ⟨qp, rfl⟩ : ∃ qp, q = r + qp := ⟨q - r, by omega⟩
  have hqp : 0 < qp := by omega
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  have hx : r + L + 1 = M.length := hlen
  have hqx : r + qp < r + L := par_lt M 0 _ _ hq
  have hqM : r + qp < M.length := by omega
  obtain ⟨Txb, Tqb, Te2pq, Tclq, Tclpq⟩ := t2_qn_struct hX hJ hlen hr hq hqp hpq0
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
    rintro b' i ⟨rfl, rfl⟩; exact ChgX.snb he1q (by omega) hxq Txb
  have hSA : ∀ b i, SVq (r + qp) b i → Anc0 M i (r + L) ∧ i < r + L := by
    rintro b' i ⟨rfl, rfl⟩; exact ⟨hAq, hqx⟩
  have hVSh := fun i (hi : i < r + L) hns hD =>
    vsh_S hx I.r0p I.z2 I.sd I.z1 I.uat I.uab hXu hSC hSA (i := i) hi hns hD
  have hns : ¬ SVq (r + qp) false b := fun h => hbq h.2
  have hpd := (hVSh b hb hns hD).1
  cases hD with
  | seed hs => exact absurd hs hns
  | vpar _ hp hdm => exact absurd hdm (hpd _ hp)
  | vbump _ h2' _ _ _ _ => exact absurd h2 h2'
  | @vupg _ k _ _ hu hdk =>
      by_cases hkq : k = r + qp
      · exact Or.inl (hkq ▸ hu)
      by_cases hk1 : k = b + 1
      · subst hk1; exact Or.inr ⟨hu, hdk⟩
      exfalso
      have hkM : k < M.length := upg_lt (by omega) hu
      have hkx : k < r + L := by
        rcases Nat.lt_or_ge k (r + L) with h | h
        · exact h
        · exact absurd (show k = r + L by omega ▸ hu) (hXu b)
      obtain ⟨m, -, -, hcolk, -⟩ := upg_spec hu
      have he2k : entry M 2 k ≠ 0 := by
        have := e2_of_col hcolk; omega
      obtain ⟨Lb, Kb, j, kk, hchk, hjb, -⟩ := (hVSh k hkx (fun h => hkq h.2) hdk).2 he2k
      have htop : topped M k = true := by
        unfold topped; rw [hchk, List.getLast?_append]; simp [hjb]
      have := I.uat b k hu hk1
      rw [htop] at this; cases this

end Ytosk

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

/-- **The chain of frames below `r` with the level field only where `b` upgrades to `b + 1` inside `D`**. -/
inductive ArgChZ8 (N M : Mat) (τ ρ : Valn) (r q : Nat) : Nat → Prop
  | nil {c : Nat} : CL M c = [] → ArgChZ8 N M τ ρ r q c
  | nn {c b : Nat} {pre : List Nat} : CL M c = pre ++ [b] →
      ¬ ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) →
      (entry M 2 b = 0 → upg M b = some (b + 1) → DepS M (SVq q) false (b + 1) →
        τ.v b = ρ.v b ∨ par M 1 b = some c ∨ par M 1 b = some r) →
      ArgChZ8 N M τ ρ r q c
  | tt {c b : Nat} {pre : List Nat} : CL M c = pre ++ [b] →
      ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) →
      (pre ≠ [] → (∀ g ∈ summands (argT N τ b), ¬ g < psi (succ (ρ.v b)) z z) →
        (∀ g ∈ summands (argT M ρ b), ¬ g < psi (succ (ρ.v b)) z z) →
        lt (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (argT N τ b) = true) →
      ArgChZ8 N M τ ρ r q b → ArgChZ8 N M τ ρ r q c

/-- **`ArgChZ7` from `ArgChZ8`**: off `D` the value of `b` is kept, and in `D` the column `b` upgrades to `q` (then
`P_1(b) = r`) or to `b + 1` inside `D`. -/
theorem argZ7_of_Z8 {N M : Mat} {τ ρ : Valn} {r q x : Nat} (hlen : x + 1 = M.length)
    (hqx : par M 0 x = some q) (hpq0 : par M 0 q = some r) (hnq : ¬ Counted M r q)
    (hoff : ∀ i, i < x → ¬ DepS M (SVq q) false i → τ.v i = ρ.v i)
    (hdv : ∀ b, b < x → b ≠ q → entry M 2 b = 0 → DepS M (SVq q) false b →
      upg M b = some q ∨ (upg M b = some (b + 1) ∧ DepS M (SVq q) false (b + 1)))
    (hp1q : ∀ b, upg M b = some q → par M 1 b = some r) :
    ∀ {c : Nat}, ArgChZ8 N M τ ρ r q c → c ≠ q → ArgChZ7 N M τ ρ r c := by
  have hbq : ∀ {c b : Nat}, b ∈ CL M c → b ≠ q := by
    intro c b hbm hbq
    subst hbq
    have hbc : par M 0 b = some c := (mem_children_iff.mp (cl_mem_children hbm)).2
    have hcr : c = r := Option.some.inj (hbc.symm.trans hpq0)
    subst hcr
    exact hnq (of_decide_eq_true (List.mem_filter.mp hbm).2)
  intro c h
  induction h with
  | nil h => intro _; exact ArgChZ7.nil h
  | @nn c b pre hM' hn hlev =>
    intro hcq
    refine ArgChZ7.nn hM' hn (fun h2 _ => ?_)
    have hbm : b ∈ CL M c := by rw [hM']; simp
    have hbc : par M 0 b = some c := (mem_children_iff.mp (cl_mem_children hbm)).2
    have hbx : b < x := by
      have := (mem_children (cl_mem_children hbm)).2
      rcases Nat.lt_or_ge b x with h | h
      · exact h
      · exfalso
        have hbx' : b = x := by omega
        subst hbx'
        exact hcq (Option.some.inj (hbc.symm.trans hqx))
    by_cases hD : DepS M (SVq q) false b
    · rcases hdv b hbx (hbq hbm) h2 hD with hq' | ⟨hu1, hD1⟩
      · exact Or.inr (Or.inr (hp1q b hq'))
      · exact hlev h2 hu1 hD1
    · exact Or.inl (hoff b hbx hD)
  | @tt c b pre hM' ht hF3 _ ih =>
    intro _
    exact ArgChZ7.tt hM' ht hF3 (ih (hbq (show b ∈ CL M c by rw [hM']; simp)))

/-- **Residual (t2, C1):** `C1ArgChZ7` with the chain `ArgChZ8`. -/
def C1ArgChZ8 (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ∀ pre b, CL M r = pre ++ [b] →
      ChTrig (ρ.v r) (spArg (ρ.v r) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) →
      (pre ≠ [] → (∀ g ∈ summands (argT (M.take (r + L)) τ b), ¬ g < psi (succ (ρ.v b)) z z) →
        (∀ g ∈ summands (argT M ρ b), ¬ g < psi (succ (ρ.v b)) z z) →
        lt (spArg (ρ.v r) z (sumN (pre.map ρ.o))) (argT (M.take (r + L)) τ b) = true) ∧
      ArgChZ8 (M.take (r + L)) M τ ρ r q b

/-- **`C1ArgChZ7` from `C1ArgChZ8`** (`c1_off`, `c1_depv_e2zero`, `c1_par1_q`). -/
theorem c1ArgChZ7_of_Z8 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (h : C1ArgChZ8 M ρ) : C1ArgChZ7 M ρ := by
  intro r L hlen hr q hq hqr hncl hun τ hτ pre b hcl ht
  have I := coreW C.S C.I
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hx : r + L + 1 = M.length := hlen
  obtain ⟨-, hR1, -, -⟩ := t2_drop_ctxV3 I (C.drop (by omega)) hx
  have hpq0 := par0_q_t2 C.std C.ne I hlen hr hq hqr
  have hnq := c1_q_uncounted hlen hq hqr hpq0 hncl
  obtain ⟨hB, hZ⟩ := h r L hlen hr q hq hqr hncl hun τ hτ pre b hcl ht
  refine ⟨hB, argZ7_of_Z8 hlen hq hpq0 hnq
    (fun i hi => ((c1_off C.std C.ne I hlen hr hq hqr hncl hun hτ hR1) i hi).2)
    (fun b hb hbq h2 hD => c1_depv_e2zero C.std C.ne I hlen hr hq hqr hb hbq h2 hD)
    (fun b hu => ?_) hZ ?_⟩
  · obtain ⟨m, hm1b, hm1k, -, -⟩ := upg_spec hu
    exact hm1b.trans (hm1k.symm.trans (c1_par1_q C.std C.ne I hlen hr hq hqr hncl))
  · intro hbq
    subst hbq
    have hbm : b ∈ CL M r := by rw [hcl]; simp
    exact hnq (of_decide_eq_true (List.mem_filter.mp hbm).2)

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
    (hChZ8 : T2AtV3 (fun M ρ => ACpF.C1ArgChZ8 M ρ))
    (hAbsC1 : T2AtV3 (fun M ρ => ACpF.C1AbsW M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL hChZ8 hAbsC1 hLast2 hCopy hKG3

/-- **The top theorem with `C1ArgChZ8`** (2026-12-11): the level field only where `b` upgrades to `b + 1` inside `D`
(`c1ArgChZ7_of_Z8`). -/
theorem translation_order_res88
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res87 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChZ7_of_Z8 C (hChZ8 M ρ rk C hz h2))
    hAbsC1 hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res98
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res97 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChZ7_of_Z8 C (hChZ8 M ρ rk C hz h2))
    hAbsC1 hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end

#print axioms translation_order_res88
#print axioms translation_surj_res98

end Ytosk.V3Main.SeedPF
