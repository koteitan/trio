/-
**後続の型（t = 0）の基の補題（項のレベル）。2026-11-15。**

`fsD` の道の終わりが `a = ψ_s(Y+1)`（後続の引数）で、展開では `a` が写し `m = ψ_s(Y)` の並びに置き換わる。
`fsD(a, k) = m·k`（`fsD_succArg`）。

- `spArg_mulT_ge`（鎖）: 状態が `P ++ m·i` 以上なら、`m` をさらに `j` 個足した状態は `P ++ m·(i+j)` 以上。
- `step_lb_succ` : `fsD(step v pre s (Y+1), k) ≤ spArg v pre (m·(k+1))`（写しが k+1 個あれば足りる）
- `step_lb_succ0` : `Y = 0` なら k 個で足りる。
- `omega_lb_succ` : `fsD(ω^{B ++ a}, k) ≤ ω^{B ++ m·(k+1)}`

測定: tmp/claude/lb/test_succ.py（大きさ 4・3・4 の総当たり、例外 0）。k 個では足りない場合がある
（引き金つきで `Y` に低い部分がないとき、最初の 1 個は `H s Y = Y` に吸われる）。
-/
import Ytosk.V3LBEngineG

namespace Ytosk.LB
open T

/-- `m·j + m = m·(j+1)`. -/
theorem add_mulT (s Y : T) : ∀ j : Nat, add (mulT (psi s Y z) j) (psi s Y z) = mulT (psi s Y z) (j + 1)
  | 0 => by simp [mulT]
  | j + 1 => by
    have ih := add_mulT s Y j
    show add (app (psi s Y z) (mulT (psi s Y z) j)) (psi s Y z) = app (psi s Y z) (mulT (psi s Y z) (j + 1))
    simp only [app_psi, app_z]
    rw [add_psi_psi, if_neg (lt_irrefl _), ih]

theorem mulT_le_succ (m : T) (j : Nat) : mulT m j ≤ mulT m (j + 1) := by
  induction j with
  | zero => exact z_le _
  | succ j ih =>
    show app m (mulT m j) ≤ app m (mulT m (j + 1))
    exact app_le_app_left m ih

/-- `spArg` over `m·(j+1)` takes one step and continues. -/
theorem spArg_mulT_succ (v b s Y : T) (j : Nat) :
    spArg v b (mulT (psi s Y z) (j + 1)) = spArg v (step v b s Y z) (mulT (psi s Y z) j) := by
  show spArg v b (app (psi s Y z) (mulT (psi s Y z) j)) = _
  simp only [app_psi, app_z]
  rw [spArg_cons, step_rest v b s Y _ z]

/-- **The chain.** If the state is at least `P ++ m·i` (every summand of `P` at least `m`), then after `j` more
copies of `m` it is at least `P ++ m·(i+j)`. -/
theorem spArg_mulT_ge {v s Y P : T} (hm : isOT (psi s Y z) = true)
    (hP : ∀ q ∈ summands P, ¬ q < psi s Y z) :
    ∀ (j i : Nat) (b : T), isOT b = true → app P (mulT (psi s Y z) i) ≤ b →
      app P (mulT (psi s Y z) (i + j)) ≤ spArg v b (mulT (psi s Y z) j)
  | 0, i, b, _, h => by simpa [mulT, spArg] using h
  | j + 1, i, b, hb, h => by
    rw [spArg_mulT_succ]
    have hb1 : isOT (step v b s Y z) = true := isOT_step hb hm
    have h1 : app P (mulT (psi s Y z) (i + 1)) ≤ step v b s Y z := by
      refine le_trans ?_ (add_le_step hm)
      have h2 := add_le_add_right (psi s Y z) hb hm h
      rw [add_app_hi (mulT (psi s Y z) i) hP, add_mulT] at h2
      exact h2
    have := spArg_mulT_ge (v := v) hm hP j (i + 1) (step v b s Y z) hb1 h1
    rwa [show i + 1 + j = i + (j + 1) by omega] at this

section
variable {v pre s Y : T}

/-- The leading part of `pre` kept by `add pre a`: its summands are at least `a`. -/
theorem add_prefix_ge (s y : T) (b : T) :
    ∃ B X, b = app B X ∧ X < psi s y z ∧ add b (psi s y z) = app B (psi s y z) ∧
      ∀ q ∈ summands B, psi s y z ≤ q := by
  obtain ⟨B, X, hb, hX, he⟩ := add_prefix s y b
  refine ⟨B, X, hb, hX, he, fun q hq => ?_⟩
  apply add_summands_ge b q
  rw [he, summands_app]; exact List.mem_append_left _ hq

theorem psi_lt_succ_arg (s Y : T) : psi s Y z < psi s (app Y one) z := by
  rw [psi_lt_psi_z_iff]; exact Or.inr ⟨rfl, lt_app_of (by simp [one])⟩

/-- **The lower bound at an `o` frame whose child has a successor argument**: `k + 1` copies suffice. -/
theorem step_lb_succ (k : Nat) (hpre : isOT pre = true) (ha : isOT (psi s (app Y one) z) = true)
    (hm : isOT (psi s Y z) = true) :
    fsD (step v pre s (app Y one) z) (natT k) ≤ spArg v pre (mulT (psi s Y z) (k + 1)) := by
  have hma := psi_lt_succ_arg s Y
  by_cases hT : Trig v pre s (app Y one)
  · -- trigger on the old side: `pre ≤ Y`
    have hpY : pre ≤ Y := lt_succ_iff.mp hT.1
    rw [step_trig hT]
    obtain ⟨hi, lo, rfl, hge, hhd, hsp⟩ := split_decomp (psi (succ s) z z) Y
    have hone : one < psi (succ s) z z := by
      unfold one; rw [psi_lt_psi_z_iff]
      exact Or.inl (lt_of_le_of_lt (z_le s) (lt_succ_self s))
    have hlo1 : app lo one ≠ z := fun h => by have := (app_eq_z h).2; simp [one] at this
    have hhd1 : app lo one = z ∨ head (app lo one) < psi (succ s) z z := by
      right
      rcases hhd with rfl | h
      · simpa [head, one] using hone
      · cases lo with
        | z => simpa [head, one] using hone
        | psi a1 b1 c1 => simpa [head] using h
    rw [app_assoc] at ha ⊢
    rw [H_app ha hge hhd1, if_neg hlo1, fsD_app hi (by simp), ← app_assoc, WfCofC1.fsD_succArg]
    have hPm : ∀ q ∈ summands hi, ¬ q < psi s (app hi lo) z := fun q hq hq' =>
      hge q hq (lt_trans hq' (by rw [psi_lt_psi_z_iff]; exact Or.inl (lt_succ_self s)))
    rw [spArg_mulT_succ]
    have hb1 : isOT (step v pre s (app hi lo) z) = true := isOT_step hpre hm
    by_cases hT' : Trig v pre s (app hi lo)
    · rw [step_trig hT', H_app hm hge hhd]
      by_cases hlo : lo = z
      · subst hlo
        rw [if_pos rfl]
        simp only [app_z_right] at hm hPm hb1 hT' ⊢
        have hhi : isOT hi = true := isOT_arg hm
        have := spArg_mulT_ge (v := v) hm hPm k 0 hi hhi (by simp [mulT])
        simpa using this
      · rw [if_neg hlo]
        have hot : isOT (app hi (psi s (app hi lo) z)) = true := by
          have := isOT_step hpre hm (a := v)
          rw [step_trig hT', H_app hm hge hhd, if_neg hlo] at this; exact this
        have := spArg_mulT_ge (v := v) hm hPm k 1 _ hot (by simp [mulT])
        refine le_trans (app_le_app_left hi ?_) this
        rw [show 1 + k = k + 1 by omega]; exact mulT_le_succ _ k
    · -- no trigger for the first copy: `pre = Y`
      have hpe : pre = app hi lo := by
        rcases (le_iff _ _).mp hpY with hlt | heq
        · exfalso
          apply hT'
          refine ⟨hlt, ?_⟩
          have h2 : psi v z z < psi s (app (app hi lo) one) z := hT.2
          show psi v z z < psi s (app hi lo) z
          rw [psi_lt_psi_z_iff] at h2 ⊢
          rcases h2 with h2 | ⟨rfl, _⟩
          · exact Or.inl h2
          · exact Or.inr ⟨rfl, lt_of_le_of_lt (z_le pre) hlt⟩
        · exact heq
      subst hpe
      rw [step_notrig hT', add_app_hi lo hPm]
      have hot : isOT (app hi (add lo (psi s (app hi lo) z))) = true := by
        have := isOT_step hpre hm (a := v)
        rw [step_notrig hT', add_app_hi lo hPm] at this; exact this
      have h1 : app hi (mulT (psi s (app hi lo) z) 1) ≤ app hi (add lo (psi s (app hi lo) z)) := by
        apply app_le_app_left
        simpa [mulT] using le_add_left_self hm lo
      have := spArg_mulT_ge (v := v) hm hPm k 1 _ hot h1
      refine le_trans (app_le_app_left hi ?_) this
      rw [show 1 + k = k + 1 by omega]; exact mulT_le_succ _ k
  · -- no trigger on the old side
    rw [step_notrig hT]
    obtain ⟨B, X, hb, hX, he, hBge⟩ := add_prefix_ge s (app Y one) pre
    rw [he, fsD_app B (by simp), WfCofC1.fsD_succArg]
    have hPm : ∀ q ∈ summands B, ¬ q < psi s Y z := fun q hq hq' =>
      absurd (lt_of_le_of_lt (hBge q hq) (lt_trans hq' hma)) (lt_irrefl _)
    have h0 : app B (mulT (psi s Y z) 0) ≤ pre := by
      simp only [mulT, app_z_right]; rw [hb]; exact le_app_self _ _
    have := spArg_mulT_ge (v := v) hm hPm (k + 1) 0 pre hpre h0
    refine le_trans (app_le_app_left B ?_) this
    rw [show 0 + (k + 1) = k + 1 by omega]; exact mulT_le_succ _ k

/-- **`Y = 0`**: `k` copies suffice (the copies `Ω_s` never trigger). -/
theorem step_lb_succ0 (k : Nat) (hpre : isOT pre = true) (ha : isOT (psi s one z) = true)
    (hm : isOT (psi s z z) = true) :
    fsD (step v pre s one z) (natT k) ≤ spArg v pre (mulT (psi s z z) k) := by
  have hone : (one : T) = app z one := by simp
  by_cases hT : Trig v pre s one
  · have hpz : pre = z := lt_one_iff.mp hT.1
    subst hpz
    rw [step_trig hT]
    have hone' : one < psi (succ s) z z := by
      unfold one; rw [psi_lt_psi_z_iff]
      exact Or.inl (lt_of_le_of_lt (z_le s) (lt_succ_self s))
    have hH : H s one = psi s one z := by
      have h := H_app (s := s) (hi := z) (lo := one) (by simpa using ha) (by simp [summands])
        (Or.inr (by simpa [head, one] using hone'))
      rw [if_neg (by simp [one])] at h
      simpa using h
    rw [hH, hone, WfCofC1.fsD_succArg]
    have := spArg_mulT_ge (v := v) (P := z) hm (by simp [summands]) k 0 z rfl (by simp [mulT])
    simpa using this
  · rw [step_notrig hT]
    obtain ⟨B, X, hb, hX, he, hBge⟩ := add_prefix_ge s one pre
    rw [he, fsD_app B (by simp)]
    have hf : fsD (psi s one z) (natT k) = mulT (psi s z z) k := by
      have := WfCofC1.fsD_succArg s z k
      simpa using this
    rw [hf]
    have hma : psi s z z < psi s one z := by
      rw [psi_lt_psi_z_iff]; exact Or.inr ⟨rfl, T.z_lt_psi _ _ _⟩
    have hPm : ∀ q ∈ summands B, ¬ q < psi s z z := fun q hq hq' =>
      absurd (lt_of_le_of_lt (hBge q hq) (lt_trans hq' hma)) (lt_irrefl _)
    have h0 : app B (mulT (psi s z z) 0) ≤ pre := by
      simp only [mulT, app_z_right]; rw [hb]; exact le_app_self _ _
    have := spArg_mulT_ge (v := v) hm hPm k 0 pre hpre h0
    simpa using this

end

/-! ## ω の層（後続の引数） -/

theorem mulT_succ_psi (s Y : T) (k : Nat) :
    mulT (psi s Y z) (k + 1) = psi s Y (mulT (psi s Y z) k) := rfl

theorem mulT_succ_lt (s Y : T) (k : Nat) : mulT (psi s Y z) (k + 1) < psi s (app Y one) z := by
  rw [mulT_succ_psi, T.psi_lt_psi]; exact Or.inr (Or.inl ⟨rfl, lt_app_of (by simp [one])⟩)

/-- The split of `Y + 1` at `Ω_{s+1}`: the low part is nonzero. -/
theorem split_succ {s hi lo : T} (hge : ∀ q ∈ summands hi, ¬ q < psi (succ s) z z)
    (hhd : lo = z ∨ head lo < psi (succ s) z z) :
    split (app (app hi lo) one) (psi (succ s) z z) = (hi, app lo one) ∧ app lo one ≠ z := by
  have hone : one < psi (succ s) z z := by
    unfold one; rw [psi_lt_psi_z_iff]
    exact Or.inl (lt_of_le_of_lt (z_le s) (lt_succ_self s))
  have hlo1 : app lo one ≠ z := fun h => by have := (app_eq_z h).2; simp [one] at this
  refine ⟨?_, hlo1⟩
  rw [app_assoc]
  apply split_app_of hge
  right
  rcases hhd with rfl | h
  · simpa [head, one] using hone
  · cases lo with
    | z => simpa [head, one] using hone
    | psi a1 b1 c1 => simpa [head] using h

/-- **The lower bound through one `ω` layer whose last summand has a successor argument.** -/
theorem omega_lb_succ {B s Y : T} (k : Nat) (hX : isOT (app B (psi s (app Y one) z)) = true)
    (hX1 : isOT (app B (mulT (psi s Y z) (k + 1))) = true) :
    fsD (omega (app B (psi s (app Y one) z))) (natT k) ≤ omega (app B (mulT (psi s Y z) (k + 1))) := by
  have hne : psi s (app Y one) z ≠ one := by
    intro h; unfold one at h
    obtain ⟨-, h2, -⟩ := T.psi.inj h
    have := (app_eq_z h2).2; simp at this
  have hXz : app B (psi s (app Y one) z) ≠ z := fun h => by have := (app_eq_z h).2; cases this
  have hXs : isSucc (app B (psi s (app Y one) z)) = false := by
    rw [isSucc_app B (by simp)]; exact isSucc_psi_nz hne
  have hfa := WfCofC1.fsD_succArg s Y k
  have hk := mulT_le_succ (psi s Y z) k
  by_cases hE : app B (psi s (app Y one) z) < E0
  · have hE' : app B (mulT (psi s Y z) (k + 1)) < E0 :=
      lt_of_le_of_lt (app_le_app_left B (le_of_lt (mulT_succ_lt s Y k))) hE
    rw [omega_small hE, omega_small hE', fsD_psi hXz hXs, fsD_app B (by simp), hfa, psi_z_le_iff]
    exact Or.inr ⟨rfl, app_le_app_left B hk⟩
  · cases B with
    | psi σ β B0 =>
      simp only [app_psi] at hX hX1 hXz hXs hE ⊢
      have hE' : ¬ psi σ β (app B0 (mulT (psi s Y z) (k + 1))) < E0 := by
        intro h
        obtain ⟨rfl, hb⟩ := below_E0 h
        apply hE; unfold E0; rw [T.psi_lt_psi]; exact Or.inr (Or.inl ⟨rfl, hb⟩)
      have hcz : app B0 (psi s (app Y one) z) ≠ z := fun h => by have := (app_eq_z h).2; cases this
      have hcs : isSucc (app B0 (psi s (app Y one) z)) = false := by
        rw [isSucc_app B0 (by simp)]; exact isSucc_psi_nz hne
      rw [omega_big' hX hE, omega_big' hX1 hE']
      by_cases hlo : loOf σ β = z
      · rw [if_pos hlo, if_pos hlo]
        rw [fsD_psi (by intro he; exact hcz (app_eq_z he).2) (by rw [isSucc_app _ hcz]; exact hcs),
          fsD_app _ hcz, fsD_app B0 (by simp), hfa, psi_z_le_iff]
        exact Or.inr ⟨rfl, app_le_app_left _ (app_le_app_left _ hk)⟩
      · rw [if_neg hlo, if_neg hlo]
        rw [fsD_psi (by intro he; have h2 := (app_eq_z he).2; cases h2)
          (by rw [isSucc_app _ (by simp)]; exact hXs), fsD_app _ (by simp),
          fsD_rest hcz, fsD_app B0 (by simp), hfa, psi_z_le_iff]
        exact Or.inr ⟨rfl, app_le_app_left _ (psi_le_psi_rest (app_le_app_left _ hk))⟩
    | z =>
      simp only [app_z] at hX hX1 hXz hXs hE ⊢
      obtain ⟨hi, lo, rfl, hge, hhd, hsp⟩ := split_decomp (psi (succ s) z z) Y
      obtain ⟨hsp1, hlo1⟩ := split_succ hge hhd
      have hE1 : ¬ mulT (psi s (app hi lo) z) (k + 1) < E0 := by
        rw [mulT_succ_psi]
        intro h
        obtain ⟨rfl, hb⟩ := below_E0 h
        apply hE; unfold E0; rw [T.psi_lt_psi]
        exact Or.inr (Or.inl ⟨rfl, app_one_lt_Om hb⟩)
      rw [omega_big' hX hE]
      have hhi1 : hiOf s (app (app hi lo) one) = hi := by unfold hiOf; rw [hsp1]
      have hlo1' : loOf s (app (app hi lo) one) = app lo one := by unfold loOf; rw [hsp1]
      rw [hhi1, hlo1', if_neg hlo1,
        fsD_psi (by intro he; have h2 := (app_eq_z he).2; cases h2)
          (by rw [isSucc_app _ (by simp)]; exact hXs), fsD_app hi (by simp), hfa]
      rw [mulT_succ_psi] at hX1 hE1 ⊢
      rw [omega_big' hX1 hE1]
      have hhi0 : hiOf s (app hi lo) = hi := by unfold hiOf; rw [hsp]
      have hlo0 : loOf s (app hi lo) = lo := by unfold loOf; rw [hsp]
      rw [hhi0, hlo0, psi_z_le_iff]
      refine Or.inr ⟨rfl, app_le_app_left hi ?_⟩
      by_cases hlo : lo = z
      · rw [if_pos hlo]
      · rw [if_neg hlo, ← mulT_succ_psi]; exact hk

/-- The argument of `ω^X` is not a successor when the last summand of `X` is `ψ_s(Y+1)`. -/
theorem omega_arg_not_succ_succ {B s Y : T} (hX : isOT (app B (psi s (app Y one) z)) = true) :
    ∃ σ β, omega (app B (psi s (app Y one) z)) = psi σ β z ∧ isSucc β = false := by
  have hne : psi s (app Y one) z ≠ one := by
    intro h; unfold one at h
    obtain ⟨-, h2, -⟩ := T.psi.inj h
    have := (app_eq_z h2).2; simp at this
  have hXs : isSucc (app B (psi s (app Y one) z)) = false := by
    rw [isSucc_app B (by simp)]; exact isSucc_psi_nz hne
  by_cases hE : app B (psi s (app Y one) z) < E0
  · exact ⟨z, _, omega_small hE, hXs⟩
  · cases B with
    | psi σ β B0 =>
      simp only [app_psi] at hX hXs hE ⊢
      have hcz : app B0 (psi s (app Y one) z) ≠ z := fun h => by have := (app_eq_z h).2; cases this
      refine ⟨σ, _, omega_big' hX hE, ?_⟩
      by_cases hlo : loOf σ β = z
      · rw [if_pos hlo, isSucc_app _ hcz, ← isSucc_psi_rest σ β _ hcz]; exact hXs
      · rw [if_neg hlo, isSucc_app _ (by simp)]; exact hXs
    | z =>
      simp only [app_z] at hX hXs hE ⊢
      obtain ⟨hi, lo, rfl, hge, hhd, hsp⟩ := split_decomp (psi (succ s) z z) Y
      obtain ⟨hsp1, hlo1⟩ := split_succ hge hhd
      refine ⟨s, _, omega_big' hX hE, ?_⟩
      have hlo1' : loOf s (app (app hi lo) one) = app lo one := by unfold loOf; rw [hsp1]
      rw [hlo1', if_neg hlo1, isSucc_app _ (by simp)]; exact hXs

end Ytosk.LB

#print axioms Ytosk.LB.step_lb_succ
#print axioms Ytosk.LB.step_lb_succ0
#print axioms Ytosk.LB.omega_lb_succ
#print axioms Ytosk.LB.omega_arg_not_succ_succ
