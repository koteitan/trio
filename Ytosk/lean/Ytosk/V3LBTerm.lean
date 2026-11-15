/-
**下界の枠の補題（項のレベル、o の枠）。2026-11-15。**

全射の残りの葉（展開の値の下界 `fsD(o_A(c), η) ≤ o_{A[n]}(c)`）を、x に依存する呼び出しの鎖に沿って運ぶための
項の補題。関係は「はさみうち」

    fsD(a, η) ≤ a' ≤ a        （a は古い値、a' は新しい値）

で、o の枠 `b = step v pre s y`（`a = ψ_s(y)`、`o(i) = ψ_v(b)`）を 1 段上る:

- `step_lb` : `fsD(step v pre s y, η) ≤ step v pre s' y'`
- `step_ub` : `step v pre s' y' ≤ step v pre s y`（`y = 0` のときは新しい側に引き金がないことを仮定する）
- `step_ne_z`・`step_not_succ` : 上の節の引数は 0 でなく後続でもない

測定: tmp/claude/lb/test_L1.py（項の総当たり、大きさ 5・3・4・6 で 5700 万件、乱択で大きさ 8 まで、例外 0）。
上界の仮定を外すと下界は偽（test_L1n.py）。`y = 0` で新しい側に引き金が立つと上界は偽（葉の親の枠）。
-/
import Ytosk.V3DiagBumpArgProof

namespace Ytosk.LB
open T

theorem count_pos_of_ne {η : T} (h : η ≠ z) : 0 < count η := by
  cases η with
  | z => exact absurd rfl h
  | psi a b c => simp [count]

theorem mulT_ne_z {t : T} (ht : t ≠ z) : ∀ {n : Nat}, 0 < n → mulT t n ≠ z
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, _ => by
    intro h
    simp only [mulT] at h
    exact ht (app_eq_z h).1

/-- `fsD` of a nonzero non-successor is nonzero (`η ≠ 0`). -/
theorem fsD_ne_z_of {η : T} (hη : η ≠ z) : ∀ {t : T}, t ≠ z → isSucc t = false → fsD t η ≠ z
  | z, h, _ => absurd rfl h
  | psi a b (psi c d e), _, _ => by
    show psi a b (fsD (psi c d e) η) ≠ z
    simp
  | psi a b z, _, hs => by
    unfold fsD
    by_cases hb : b = z
    · subst hb
      rw [if_pos rfl]
      by_cases ha : a = z
      · subst ha
        exfalso
        simp [isSucc, last, one] at hs
      · rw [if_neg ha]
        by_cases hsa : isSucc a = true
        · rw [if_pos hsa]; exact hη
        · rw [if_neg hsa]; simp
    · rw [if_neg hb]
      by_cases hsb : isSucc b = true
      · rw [if_pos hsb]
        exact mulT_ne_z (by simp) (count_pos_of_ne hη)
      · rw [if_neg hsb]
        cases cof b <;> simp

/-- Comparison of two single terms. -/
theorem psi_z_le_iff {a b d e : T} : psi a b z ≤ psi d e z ↔ a < d ∨ (a = d ∧ b ≤ e) := by
  rw [le_iff, psi_lt_psi_z_iff]
  constructor
  · rintro ((h | ⟨rfl, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, le_of_lt h⟩
    · obtain ⟨rfl, rfl, -⟩ := T.psi.inj h
      exact Or.inr ⟨rfl, le_refl _⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact Or.inl (Or.inl h)
    · rcases (le_iff _ _).mp h with h | rfl
      · exact Or.inl (Or.inr ⟨rfl, h⟩)
      · exact Or.inr rfl

/-- **The shape of the sandwich** at a single with nonzero non-successor argument: the subscript is kept and
the arguments are sandwiched. -/
theorem sandwich_arg {s y s' y' η : T} (hyz : y ≠ z) (hys : isSucc y = false)
    (hLB : fsD (psi s y z) η ≤ psi s' y' z) (hUB : psi s' y' z ≤ psi s y z) :
    s' = s ∧ fsD y η ≤ y' ∧ y' ≤ y := by
  rw [fsD_psi hyz hys] at hLB
  rw [psi_z_le_iff] at hLB hUB
  rcases hLB with h1 | ⟨rfl, h1⟩
  · rcases hUB with h2 | ⟨rfl, _⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · exact absurd h1 (lt_irrefl _)
  · rcases hUB with h2 | ⟨_, h2⟩
    · exact absurd h2 (lt_irrefl _)
    · exact ⟨rfl, h1, h2⟩

/-- A term is the concatenation of its part at or above `θ` and the rest. -/
theorem split_decomp (θ y : T) : ∃ hi lo, y = app hi lo ∧ (∀ q ∈ summands hi, ¬ q < θ) ∧
    (lo = z ∨ head lo < θ) ∧ split y θ = (hi, lo) :=
  ⟨(split y θ).1, (split y θ).2, (split_app θ y).symm, split_fst_ge θ y, split_snd_head θ y, rfl⟩

/-- `H` on a split argument. -/
theorem H_app {s hi lo : T} (hy : isOT (psi s (app hi lo) z) = true)
    (hge : ∀ q ∈ summands hi, ¬ q < psi (succ s) z z) (hhd : lo = z ∨ head lo < psi (succ s) z z) :
    H s (app hi lo) = app hi (if lo = z then z else psi s (app hi lo) z) := by
  rw [H_eq hy, split_app_of hge hhd]

/-- Adding a single term below every summand of the leading part `B`. -/
theorem add_app_hi {d e : T} : ∀ {B : T} (X : T), (∀ q ∈ summands B, ¬ q < psi d e z) →
    add (app B X) (psi d e z) = app B (add X (psi d e z))
  | z, X, _ => by simp
  | psi a b c, X, h => by
    simp only [app_psi]
    rw [add_psi_psi, if_neg (h (psi a b z) (by simp [summands]))]
    rw [add_app_hi X (fun q hq => h q (by simp [summands, hq]))]

theorem pos_of_ne_z {t : T} (h : t ≠ z) : z < t := by
  cases t with
  | z => exact absurd rfl h
  | psi => exact T.z_lt_psi _ _ _

section
variable {v pre s y s' y' η : T}

/-- The trigger of the `sp` step (as `WfQrL16.Trig`). -/
def Trig (v pre s y : T) : Prop := lt pre y = true ∧ lt (psi v z z) (psi s y z) = true

theorem step_trig (h : Trig v pre s y) : step v pre s y z = H s y := by
  unfold Trig at h; unfold step; rw [if_pos h]

theorem step_notrig (h : ¬ Trig v pre s y) : step v pre s y z = add pre (psi s y z) := by
  unfold Trig at h; unfold step; rw [if_neg h]

/-- `fsD` through `add pre ·` (no trigger on the old side). -/
theorem fsD_add_le (hpre : isOT pre = true) {a' : T} (ha' : Single a')
    (hLB : fsD (psi s y z) η ≤ a') (hUB : a' ≤ psi s y z) :
    fsD (add pre (psi s y z)) η ≤ add pre a' := by
  obtain ⟨B, Q, hB, hB', hQ⟩ := add_exchangeQ hpre ha' hUB
  rw [hB, hB', fsD_app B (by simp)]
  apply app_le_app_left
  exact le_trans hLB (WfQrH6.le_app_Q (fun q hq => (hQ q hq).1))

/-- Every step is at least the sum. -/
theorem add_le_step (hy : isOT (psi s y z) = true) : add pre (psi s y z) ≤ step v pre s y z := by
  by_cases h : Trig v pre s y
  · rw [step_trig h]; exact add_le_H hy h.1
  · rw [step_notrig h]

/-- With a trigger on the old side and a nonzero new argument, no trigger on the new side means `y' ≤ pre`. -/
theorem le_pre_of_notrig (hT : Trig v pre s y) (hy'z : y' ≠ z) (hT' : ¬ Trig v pre s y') : y' ≤ pre := by
  have hsec : psi v z z < psi s y' z := by
    have h2 : psi v z z < psi s y z := hT.2
    rw [psi_lt_psi_z_iff] at h2 ⊢
    rcases h2 with h2 | ⟨rfl, _⟩
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, pos_of_ne_z hy'z⟩
  by_contra hc
  exact hT' ⟨lt_of_not_ge hc, hsec⟩

/-- **The lower bound through one `o` frame.** -/
theorem step_lb (hη : η ≠ z) (hpre : isOT pre = true) (hy : isOT (psi s y z) = true)
    (hy' : isOT (psi s' y' z) = true) (hys : isSucc y = false)
    (hLB : fsD (psi s y z) η ≤ psi s' y' z) (hUB : psi s' y' z ≤ psi s y z) :
    fsD (step v pre s y z) η ≤ step v pre s' y' z := by
  by_cases hT : Trig v pre s y
  · have hyz : y ≠ z := fun h => by subst h; exact T.not_lt_z _ hT.1
    obtain ⟨rfl, hl, hu⟩ := sandwich_arg hyz hys hLB hUB
    have hfy : fsD y η ≠ z := fsD_ne_z_of hη hyz hys
    have hy'z : y' ≠ z := fun h => by subst h; exact hfy (le_antisymm hl (z_le _))
    rw [step_trig hT]
    obtain ⟨hi, lo, rfl, hge, hhd, hsp⟩ := split_decomp (psi (succ s') z z) y
    obtain ⟨hi', lo', rfl, hge', hhd', hsp'⟩ := split_decomp (psi (succ s') z z) y'
    rw [H_app hy hge hhd]
    by_cases hlo : lo = z
    · subst hlo
      rw [if_pos rfl]
      simp only [app_z_right] at hl hu hyz hys hfy hsp ⊢
      refine le_trans hl ?_
      by_cases hT' : Trig v pre s' (app hi' lo')
      · rw [step_trig hT']; exact le_H hy'
      · rw [step_notrig hT']
        exact le_trans (le_pre_of_notrig hT hy'z hT') (le_of_lt (lt_add_principal s' _ pre))
    · rw [if_neg hlo]
      have hfyE : fsD (app hi lo) η = app hi (fsD lo η) := fsD_app hi hlo η
      have hlos : isSucc lo = false := by rw [← isSucc_app hi hlo]; exact hys
      have hflo : fsD lo η ≠ z := fsD_ne_z_of hη hlo hlos
      have hl2 : app hi (fsD lo η) ≤ app hi' lo' := by rw [← hfyE]; exact hl
      have hflo_le : fsD lo η ≤ lo := by
        by_contra hc
        exact absurd (app_lt_app_left hi (lt_of_not_ge hc)) (not_lt_of_ge (le_trans hl2 hu))
      have hhdf : head (fsD lo η) < psi (succ s') z z := by
        rcases hhd with h | h
        · exact absurd h hlo
        · rcases (le_iff _ _).mp hflo_le with h2 | h2
          · exact lt_of_le_of_lt (head_le_of_lt h2) h
          · rw [h2]; exact h
      have hhi' : hi' = hi := by
        apply le_antisymm
        · have := hi_le_of_le (t := psi (succ s') z z) hu
          rw [hsp', hsp] at this; exact this
        · have := hi_le_of_le (t := psi (succ s') z z) hl2
          rw [split_app_of hge (Or.inr hhdf), hsp'] at this; exact this
      subst hhi'
      have hlo' : lo' ≠ z := by
        rintro rfl
        simp only [app_z_right] at hl2
        exact absurd hl2 (not_le_of_gt (lt_app_of hflo))
      rw [fsD_app hi' (by simp), fsD_psi hyz hys]
      by_cases hT' : Trig v pre s' (app hi' lo')
      · rw [step_trig hT', H_app hy' hge' hhd', if_neg hlo']
        apply app_le_app_left
        rw [psi_z_le_iff]; exact Or.inr ⟨rfl, hl⟩
      · rw [step_notrig hT']
        have hpy := le_pre_of_notrig hT hy'z hT'
        obtain ⟨ph, pl, rfl, hgep, hhdp, hspp⟩ := split_decomp (psi (succ s') z z) pre
        have hph : ph = hi' := by
          apply le_antisymm
          · have := hi_le_of_le (t := psi (succ s') z z) (le_of_lt (show app ph pl < app hi' lo from hT.1))
            rw [hspp, hsp] at this; exact this
          · have := hi_le_of_le (t := psi (succ s') z z) hpy
            rw [hsp', hspp] at this; exact this
        subst hph
        have hlt : psi s' (app ph lo') z < psi (succ s') z z := by
          rw [psi_lt_psi_z_iff]; exact Or.inl (lt_succ_self s')
        rw [add_app_hi pl (fun q hq hq' => hgep q hq (lt_trans hq' hlt))]
        apply app_le_app_left
        refine le_trans ?_ (le_add_left_self hy' pl)
        rw [psi_z_le_iff]; exact Or.inr ⟨rfl, hl⟩
  · rw [step_notrig hT]
    exact le_trans (fsD_add_le hpre ⟨hy', _, _, rfl⟩ hLB hUB) (add_le_step hy')

/-- **The upper bound through one `o` frame.** When the old argument is `0`, the new side must have no trigger
(this is the frame of the parent of the leaf, where the bound can fail). -/
theorem step_ub (hy : isOT (psi s y z) = true) (hy' : isOT (psi s' y' z) = true)
    (hys : isSucc y = false) (hLB : fsD (psi s y z) η ≤ psi s' y' z) (hUB : psi s' y' z ≤ psi s y z)
    (hleaf : y = z → ¬ Trig v pre s' y') :
    step v pre s' y' z ≤ step v pre s y z := by
  by_cases hT : Trig v pre s y
  · have hyz : y ≠ z := fun h => by subst h; exact T.not_lt_z _ hT.1
    obtain ⟨rfl, hl, hu⟩ := sandwich_arg hyz hys hLB hUB
    rw [step_trig hT]
    by_cases hT' : Trig v pre s' y'
    · rw [step_trig hT']
      rcases (le_iff _ _).mp hu with h | rfl
      · exact le_of_lt (H_lt_H hy' hy h)
      · exact le_refl _
    · rw [step_notrig hT']
      exact le_trans (add_le_add_left pre hUB) (add_le_H hy hT.1)
  · rw [step_notrig hT]
    have hT' : ¬ Trig v pre s' y' := by
      by_cases hyz : y = z
      · exact hleaf hyz
      · obtain ⟨rfl, hl, hu⟩ := sandwich_arg hyz hys hLB hUB
        intro hT'
        exact hT ⟨lt_of_lt_of_le hT'.1 hu, lt_of_lt_of_le hT'.2 hUB⟩
    rw [step_notrig hT']
    exact add_le_add_left pre hUB

theorem step_ne_z (hy : isOT (psi s y z) = true) : step v pre s y z ≠ z := by
  intro h
  by_cases hT : Trig v pre s y
  · rw [step_trig hT] at h
    have h1 : pre < H s y := lt_of_lt_of_le hT.1 (le_H hy)
    rw [h] at h1; exact T.not_lt_z _ h1
  · rw [step_notrig hT] at h
    have h1 := lt_add_principal s y pre
    rw [h] at h1; exact T.not_lt_z _ h1

/-- The new state is not a successor (the top node is not the end of the `fsD` path). -/
theorem step_not_succ (hy : isOT (psi s y z) = true) (hys : isSucc y = false)
    (hne : psi s y z ≠ one) : isSucc (step v pre s y z) = false := by
  have ha : isSucc (psi s y z) = false := isSucc_psi_nz hne
  by_cases hT : Trig v pre s y
  · rw [step_trig hT]
    obtain ⟨hi, lo, rfl, hge, hhd, -⟩ := split_decomp (psi (succ s) z z) y
    rw [H_app hy hge hhd]
    by_cases hlo : lo = z
    · subst hlo
      rw [if_pos rfl]
      simp only [app_z_right] at hys ⊢
      exact hys
    · rw [if_neg hlo, isSucc_app hi (by simp)]; exact ha
  · rw [step_notrig hT]
    unfold isSucc at ha ⊢
    rw [WfCofH1.last_add_of_ne pre (by simp)]; exact ha

end

/-! ## ω の層 -/

/-- Comparison of a term with a single term on the right. -/
theorem psi_le_psi_z_iff {a b c d e : T} :
    psi a b c ≤ psi d e z ↔ a < d ∨ (a = d ∧ b < e) ∨ (a = d ∧ b = e ∧ c = z) := by
  rw [le_iff, psi_lt_psi_z_iff]
  constructor
  · rintro ((h | ⟨rfl, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · obtain ⟨rfl, rfl, rfl⟩ := T.psi.inj h
      exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  · rintro (h | ⟨rfl, h⟩ | ⟨rfl, rfl, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨rfl, h⟩)
    · exact Or.inr rfl

/-- Comparison of a single term with a term on the right. -/
theorem psi_z_le_psi_iff {a b d e f : T} : psi a b z ≤ psi d e f ↔ a < d ∨ (a = d ∧ b ≤ e) := by
  constructor
  · intro h0
    rcases (le_iff _ _).mp h0 with h | h
    · clear h0
      rw [T.psi_lt_psi] at h
      rcases h with h | ⟨rfl, h⟩ | ⟨rfl, rfl, _⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, le_of_lt h⟩
      · exact Or.inr ⟨rfl, le_refl _⟩
    · obtain ⟨rfl, rfl, -⟩ := T.psi.inj h
      exact Or.inr ⟨rfl, le_refl _⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact le_of_lt (by rw [T.psi_lt_psi]; exact Or.inl h)
    · rcases (le_iff _ _).mp h with h | rfl
      · exact le_of_lt (by rw [T.psi_lt_psi]; exact Or.inr (Or.inl ⟨rfl, h⟩))
      · exact psi_le_psi_rest (z_le _)

/-- Below `Ω_1`, a standard argument is below its `ψ_0`. -/
theorem lt_psi_z_self {t : T} (h : t < Om one) (hot : isOT (psi z t z) = true) : t < psi z t z := by
  cases t with
  | z => exact T.z_lt_psi _ _ _
  | psi u w c =>
    have hu : u = z := by
      rw [Om, T.psi_lt_psi] at h
      rcases h with h | ⟨_, h⟩ | ⟨_, _, h⟩
      · exact lt_one_iff.mp h
      · exact absurd h (T.not_lt_z _)
      · exact absurd h (T.not_lt_z _)
    subst hu
    have hw : w < psi z w c := by
      apply comps_lt hot
      simp [comps, lt]
    rw [psi_lt_psi_z_iff]; exact Or.inr ⟨rfl, hw⟩

/-- **The high part is kept in the sandwich** when the old argument has a low part. -/
theorem hi_keep {θ hi lo hi' lo' η : T} (hη : η ≠ z)
    (hge : ∀ q ∈ summands hi, ¬ q < θ) (hhd : lo = z ∨ head lo < θ) (hsp : split (app hi lo) θ = (hi, lo))
    (hsp' : split (app hi' lo') θ = (hi', lo'))
    (hlo : lo ≠ z) (hys : isSucc (app hi lo) = false)
    (hl : fsD (app hi lo) η ≤ app hi' lo') (hu : app hi' lo' ≤ app hi lo) : hi' = hi ∧ lo' ≠ z := by
  have hfyE : fsD (app hi lo) η = app hi (fsD lo η) := fsD_app hi hlo η
  have hlos : isSucc lo = false := by rw [← isSucc_app hi hlo]; exact hys
  have hflo : fsD lo η ≠ z := fsD_ne_z_of hη hlo hlos
  have hl2 : app hi (fsD lo η) ≤ app hi' lo' := by rw [← hfyE]; exact hl
  have hflo_le : fsD lo η ≤ lo := by
    by_contra hc
    exact absurd (app_lt_app_left hi (lt_of_not_ge hc)) (not_lt_of_ge (le_trans hl2 hu))
  have hhdf : head (fsD lo η) < θ := by
    rcases hhd with h | h
    · exact absurd h hlo
    · rcases (le_iff _ _).mp hflo_le with h2 | h2
      · exact lt_of_le_of_lt (head_le_of_lt h2) h
      · rw [h2]; exact h
  have hhi' : hi' = hi := by
    apply le_antisymm
    · have := hi_le_of_le (t := θ) hu
      rw [hsp', hsp] at this; exact this
    · have := hi_le_of_le (t := θ) hl2
      rw [split_app_of hge (Or.inr hhdf), hsp'] at this; exact this
  subst hhi'
  refine ⟨rfl, ?_⟩
  rintro rfl
  simp only [app_z_right] at hl2
  exact absurd hl2 (not_le_of_gt (lt_app_of hflo))

/-- The `ω` layer on single terms above `ψ_0(Ω_1)` with the same subscript and sandwiched arguments. -/
theorem omega_lb_single {η s y y1 : T} (hη : η ≠ z) (hyz : y ≠ z) (hys : isSucc y = false)
    (ha : isOT (psi s y z) = true) (ha1 : isOT (psi s y1 z) = true)
    (hl : fsD y η ≤ y1) (hu : y1 ≤ y) (hE : ¬ psi s y z < E0) :
    fsD (omega (psi s y z)) η ≤ omega (psi s y1 z) := by
  have hfy : fsD y η ≠ z := fsD_ne_z_of hη hyz hys
  have hy1z : y1 ≠ z := fun h => by subst h; exact hfy (le_antisymm hl (z_le _))
  obtain ⟨hi, lo, rfl, hge, hhd, hsp⟩ := split_decomp (psi (succ s) z z) y
  obtain ⟨hi1, lo1, rfl, hge1, hhd1, hsp1⟩ := split_decomp (psi (succ s) z z) y1
  have hhiE : hiOf s (app hi lo) = hi := by unfold hiOf; rw [hsp]
  have hloE : loOf s (app hi lo) = lo := by unfold loOf; rw [hsp]
  have hhiE1 : hiOf s (app hi1 lo1) = hi1 := by unfold hiOf; rw [hsp1]
  have hloE1 : loOf s (app hi1 lo1) = lo1 := by unfold loOf; rw [hsp1]
  rw [omega_big' ha hE, hhiE, hloE]
  by_cases hlo : lo = z
  · subst hlo
    rw [if_pos rfl]
    simp only [app_z_right] at hl hu hyz hys ⊢
    rw [fsD_psi hyz hys]
    by_cases hE1 : psi s (app hi1 lo1) z < E0
    · rw [omega_small hE1]
      obtain ⟨rfl, hb⟩ := below_E0 hE1
      rw [psi_z_le_iff]
      exact Or.inr ⟨rfl, le_trans hl (le_of_lt (lt_psi_z_self hb ha1))⟩
    · rw [omega_big' ha1 hE1, hhiE1, hloE1, psi_z_le_iff]
      refine Or.inr ⟨rfl, le_trans hl ?_⟩
      by_cases hlo1 : lo1 = z
      · subst hlo1; rw [if_pos rfl]
      · rw [if_neg hlo1]
        apply app_le_app_left
        have := split_lo_lt ha1 (by rw [hsp1]; exact hlo1)
        rw [hsp1] at this
        exact le_of_lt this
  · rw [if_neg hlo]
    obtain ⟨rfl, hlo1⟩ := hi_keep hη hge hhd hsp hsp1 hlo hys hl hu
    have hne1 : psi s (app hi1 lo) z ≠ one := by
      intro h; unfold one at h
      obtain ⟨-, h2, -⟩ := T.psi.inj h
      exact hyz h2
    rw [fsD_psi (by intro he; have h2 := (app_eq_z he).2; cases h2)
      (by rw [isSucc_app _ (by simp)]; exact isSucc_psi_nz hne1), fsD_app hi1 (by simp), fsD_psi hyz hys]
    by_cases hE1 : psi s (app hi1 lo1) z < E0
    · rw [omega_small hE1]
      obtain ⟨rfl, hb⟩ := below_E0 hE1
      have hiz : hi1 = z := by
        cases hi1 with
        | z => rfl
        | psi u w c =>
          exfalso
          apply hge1 (psi u w z) (by simp [summands])
          have h1 : psi u w z ≤ app (psi u w c) lo1 := by
            simp only [app_psi]; exact psi_le_psi_rest (z_le _)
          have h2 : psi u w z < Om one := lt_of_le_of_lt h1 hb
          simpa [Om, succ] using h2
      subst hiz
      simp only [app_z] at hl ⊢
      rw [psi_z_le_iff]; exact Or.inr ⟨rfl, psi_z_le_iff.mpr (Or.inr ⟨rfl, hl⟩)⟩
    · rw [omega_big' ha1 hE1, hhiE1, hloE1, if_neg hlo1, psi_z_le_iff]
      refine Or.inr ⟨rfl, app_le_app_left _ ?_⟩
      rw [psi_z_le_iff]; exact Or.inr ⟨rfl, hl⟩

/-- **The lower bound through one `ω` layer.** `X = B ++ a` with last summand `a = ψ_s(y)`, and `X' = B ++ R`
with `fsD(a, η) ≤ R ≤ a`. -/
theorem omega_lb {η B R s y : T} (hη : η ≠ z) (hys : isSucc y = false) (hne : psi s y z ≠ one)
    (hX : isOT (app B (psi s y z)) = true) (hX' : isOT (app B R) = true)
    (hl : fsD (psi s y z) η ≤ R) (hu : R ≤ psi s y z) :
    fsD (omega (app B (psi s y z))) η ≤ omega (app B R) := by
  have hXz : app B (psi s y z) ≠ z := fun h => by have := (app_eq_z h).2; cases this
  have hXs : isSucc (app B (psi s y z)) = false := by
    rw [isSucc_app B (by simp)]; exact isSucc_psi_nz hne
  have hXl : fsD (app B (psi s y z)) η ≤ app B R := by
    rw [fsD_app B (by simp)]; exact app_le_app_left B hl
  have hXu : app B R ≤ app B (psi s y z) := app_le_app_left B hu
  by_cases hE : app B (psi s y z) < E0
  · have hE' : app B R < E0 := lt_of_le_of_lt hXu hE
    rw [omega_small hE, omega_small hE', fsD_psi hXz hXs, psi_z_le_iff]
    exact Or.inr ⟨rfl, hXl⟩
  · cases B with
    | psi σ β B0 =>
      simp only [app_psi] at hX hX' hXz hXs hXl hXu hE ⊢
      have hE' : ¬ psi σ β (app B0 R) < E0 := by
        intro h
        obtain ⟨rfl, hb⟩ := below_E0 h
        apply hE; unfold E0; rw [T.psi_lt_psi]; exact Or.inr (Or.inl ⟨rfl, hb⟩)
      have hcz : app B0 (psi s y z) ≠ z := fun h => by have := (app_eq_z h).2; cases this
      have hcs : isSucc (app B0 (psi s y z)) = false := by
        rw [isSucc_app B0 (by simp)]; exact isSucc_psi_nz hne
      rw [omega_big' hX hE, omega_big' hX' hE']
      by_cases hlo : loOf σ β = z
      · rw [if_pos hlo, if_pos hlo]
        rw [fsD_psi (by intro he; exact hcz (app_eq_z he).2) (by rw [isSucc_app _ hcz]; exact hcs),
          fsD_app _ hcz, fsD_app B0 (by simp), psi_z_le_iff]
        exact Or.inr ⟨rfl, app_le_app_left _ (app_le_app_left _ hl)⟩
      · rw [if_neg hlo, if_neg hlo]
        rw [fsD_psi (by intro he; have h2 := (app_eq_z he).2; cases h2)
          (by rw [isSucc_app _ (by simp)]; exact hXs), fsD_app _ (by simp), psi_z_le_iff]
        exact Or.inr ⟨rfl, app_le_app_left _ hXl⟩
    | z =>
      simp only [app_z] at hX hX' hXz hXs hXl hXu hE ⊢
      by_cases hyz : y = z
      · subst hyz
        have hfix : omega (psi s z z) = psi s z z := omega_fix_nolo hX hE (by simp [loOf, split])
        rw [hfix]
        exact le_trans hl (T2SrcLeaf.self_le_omega hX')
      · have hfa : fsD (psi s y z) η = psi s (fsD y η) z := fsD_psi hyz hys η
        cases R with
        | z =>
          rw [hfa] at hl
          exact absurd (le_antisymm hl (z_le _)) (by simp)
        | psi s1 y1 c1 =>
          rw [hfa, psi_z_le_psi_iff] at hl
          rw [psi_le_psi_z_iff] at hu
          have hhead : s1 = s ∧ fsD y η ≤ y1 ∧ y1 ≤ y := by
            rcases hl with h1 | ⟨rfl, h1⟩
            · rcases hu with h2 | ⟨rfl, _⟩ | ⟨rfl, _, _⟩
              · exact absurd (lt_trans h1 h2) (lt_irrefl _)
              · exact absurd h1 (lt_irrefl _)
              · exact absurd h1 (lt_irrefl _)
            · rcases hu with h2 | ⟨_, h2⟩ | ⟨_, h2, _⟩
              · exact absurd h2 (lt_irrefl _)
              · exact ⟨rfl, h1, le_of_lt h2⟩
              · exact ⟨rfl, h1, le_of_eq h2⟩
          obtain ⟨rfl, hl1, hu1⟩ := hhead
          have ha1 : isOT (psi s1 y1 z) = true := isOT_head hX'
          refine le_trans (omega_lb_single hη hyz hys hX ha1 hl1 hu1 hE) ?_
          exact omega_le_omegaO ha1 hX' (psi_le_psi_rest (z_le _))

/-- The argument of `ω^X` is not a successor when the last summand of `X` is `ψ_s(y)` with `y` not a successor. -/
theorem omega_arg_not_succ {B s y : T} (hX : isOT (app B (psi s y z)) = true) (hys : isSucc y = false)
    (hne : psi s y z ≠ one) :
    ∃ σ β, omega (app B (psi s y z)) = psi σ β z ∧ isSucc β = false := by
  have hXz : app B (psi s y z) ≠ z := fun h => by have := (app_eq_z h).2; cases this
  have hXs : isSucc (app B (psi s y z)) = false := by
    rw [isSucc_app B (by simp)]; exact isSucc_psi_nz hne
  by_cases hE : app B (psi s y z) < E0
  · exact ⟨z, _, omega_small hE, hXs⟩
  · cases B with
    | psi σ β B0 =>
      simp only [app_psi] at hX hXs hE ⊢
      have hcz : app B0 (psi s y z) ≠ z := fun h => by have := (app_eq_z h).2; cases this
      refine ⟨σ, _, omega_big' hX hE, ?_⟩
      by_cases hlo : loOf σ β = z
      · rw [if_pos hlo, isSucc_app _ hcz, ← isSucc_psi_rest σ β _ hcz]; exact hXs
      · rw [if_neg hlo, isSucc_app _ (by simp)]; exact hXs
    | z =>
      simp only [app_z] at hX hXs hE ⊢
      refine ⟨s, _, omega_big' hX hE, ?_⟩
      by_cases hlo : loOf s y = z
      · rw [if_pos hlo, app_z_right]
        have := split_app (psi (succ s) z z) y
        unfold loOf at hlo
        rw [hlo, app_z_right] at this
        unfold hiOf; rw [this]; exact hys
      · rw [if_neg hlo, isSucc_app _ (by simp)]; exact hXs

/-! ## 狭義版（η = 0 でも使える）

`η = 0`（後続の型の `k = 0`）では `fsD` が 0 になりうるので、上の補題の `η ≠ 0` は外せない。
下界が狭義（`fsD(a, η) < a'`）なら `η` によらず成り立つ（tmp/claude/lb/test_L1z.py・test_L2z.py、例外 0）。 -/

/-- `hi_keep` with a strict lower bound instead of `η ≠ 0`. -/
theorem hi_keep' {θ hi lo hi' lo' η : T}
    (hge : ∀ q ∈ summands hi, ¬ q < θ) (hhd : lo = z ∨ head lo < θ) (hsp : split (app hi lo) θ = (hi, lo))
    (hsp' : split (app hi' lo') θ = (hi', lo')) (hlo : lo ≠ z)
    (hl : fsD (app hi lo) η < app hi' lo') (hu : app hi' lo' ≤ app hi lo) : hi' = hi ∧ lo' ≠ z := by
  have hfyE : fsD (app hi lo) η = app hi (fsD lo η) := fsD_app hi hlo η
  have hl2 : app hi (fsD lo η) < app hi' lo' := by rw [← hfyE]; exact hl
  have hflo_le : fsD lo η ≤ lo := by
    by_contra hc
    exact absurd (app_lt_app_left hi (lt_of_not_ge hc)) (not_lt_of_ge (le_trans (le_of_lt hl2) hu))
  have hhdf : fsD lo η = z ∨ head (fsD lo η) < θ := by
    by_cases hz : fsD lo η = z
    · exact Or.inl hz
    · right
      rcases hhd with h | h
      · exact absurd h hlo
      · rcases (le_iff _ _).mp hflo_le with h2 | h2
        · exact lt_of_le_of_lt (head_le_of_lt h2) h
        · rw [h2]; exact h
  have hhi' : hi' = hi := by
    apply le_antisymm
    · have := hi_le_of_le (t := θ) hu
      rw [hsp', hsp] at this; exact this
    · have := hi_le_of_le (t := θ) (le_of_lt hl2)
      rw [split_app_of hge hhdf, hsp'] at this; exact this
  subst hhi'
  refine ⟨rfl, ?_⟩
  rintro rfl
  simp only [app_z_right] at hl2
  exact absurd hl2 (not_lt_of_ge (le_app_self _ _))

section
variable {v pre s y s' y' η : T}

theorem fsD_add_lt (hpre : isOT pre = true) {a' : T} (ha' : Single a')
    (hLB : fsD (psi s y z) η < a') (hUB : a' ≤ psi s y z) :
    fsD (add pre (psi s y z)) η < add pre a' := by
  obtain ⟨B, Q, hB, hB', hQ⟩ := add_exchangeQ hpre ha' hUB
  rw [hB, hB', fsD_app B (by simp)]
  apply app_lt_app_left
  exact lt_of_lt_of_le hLB (WfQrH6.le_app_Q (fun q hq => (hQ q hq).1))

/-- **The strict lower bound through one `o` frame** (any `η`). -/
theorem step_lb_strict (hpre : isOT pre = true) (hy : isOT (psi s y z) = true)
    (hy' : isOT (psi s' y' z) = true) (hys : isSucc y = false)
    (hLB : fsD (psi s y z) η < psi s' y' z) (hUB : psi s' y' z ≤ psi s y z) :
    fsD (step v pre s y z) η < step v pre s' y' z := by
  by_cases hT : Trig v pre s y
  · have hyz : y ≠ z := fun h => by subst h; exact T.not_lt_z _ hT.1
    obtain ⟨rfl, hl, hu⟩ := sandwich_arg hyz hys (le_of_lt hLB) hUB
    have hls : fsD y η < y' := by
      rw [fsD_psi hyz hys, psi_lt_psi_z_iff] at hLB
      rcases hLB with h | ⟨_, h⟩
      · exact absurd h (lt_irrefl _)
      · exact h
    have hy'z : y' ≠ z := fun h => by subst h; exact T.not_lt_z _ hls
    rw [step_trig hT]
    obtain ⟨hi, lo, rfl, hge, hhd, hsp⟩ := split_decomp (psi (succ s') z z) y
    obtain ⟨hi', lo', rfl, hge', hhd', hsp'⟩ := split_decomp (psi (succ s') z z) y'
    rw [H_app hy hge hhd]
    by_cases hlo : lo = z
    · subst hlo
      rw [if_pos rfl]
      simp only [app_z_right] at hl hu hls hyz hys hsp ⊢
      refine lt_of_lt_of_le hls ?_
      by_cases hT' : Trig v pre s' (app hi' lo')
      · rw [step_trig hT']; exact le_H hy'
      · rw [step_notrig hT']
        exact le_trans (le_pre_of_notrig hT hy'z hT') (le_of_lt (lt_add_principal s' _ pre))
    · rw [if_neg hlo]
      obtain ⟨rfl, hlo'⟩ := hi_keep' hge hhd hsp hsp' hlo hls hu
      rw [fsD_app hi' (by simp), fsD_psi hyz hys]
      by_cases hT' : Trig v pre s' (app hi' lo')
      · rw [step_trig hT', H_app hy' hge' hhd', if_neg hlo']
        apply app_lt_app_left
        rw [psi_lt_psi_z_iff]; exact Or.inr ⟨rfl, hls⟩
      · rw [step_notrig hT']
        have hpy := le_pre_of_notrig hT hy'z hT'
        obtain ⟨ph, pl, rfl, hgep, hhdp, hspp⟩ := split_decomp (psi (succ s') z z) pre
        have hph : ph = hi' := by
          apply le_antisymm
          · have := hi_le_of_le (t := psi (succ s') z z) (le_of_lt (show app ph pl < app hi' lo from hT.1))
            rw [hspp, hsp] at this; exact this
          · have := hi_le_of_le (t := psi (succ s') z z) hpy
            rw [hsp', hspp] at this; exact this
        subst hph
        have hlt : psi s' (app ph lo') z < psi (succ s') z z := by
          rw [psi_lt_psi_z_iff]; exact Or.inl (lt_succ_self s')
        rw [add_app_hi pl (fun q hq hq' => hgep q hq (lt_trans hq' hlt))]
        apply app_lt_app_left
        refine lt_of_lt_of_le ?_ (le_add_left_self hy' pl)
        rw [psi_lt_psi_z_iff]; exact Or.inr ⟨rfl, hls⟩
  · rw [step_notrig hT]
    exact lt_of_lt_of_le (fsD_add_lt hpre ⟨hy', _, _, rfl⟩ hLB hUB) (add_le_step hy')

end

/-- The strict `ω` layer on single terms. -/
theorem omega_lb_single_strict {η s y y1 : T} (hyz : y ≠ z) (hys : isSucc y = false)
    (ha : isOT (psi s y z) = true) (ha1 : isOT (psi s y1 z) = true)
    (hl : fsD y η < y1) (hu : y1 ≤ y) (hE : ¬ psi s y z < E0) :
    fsD (omega (psi s y z)) η < omega (psi s y1 z) := by
  have hy1z : y1 ≠ z := fun h => by subst h; exact T.not_lt_z _ hl
  obtain ⟨hi, lo, rfl, hge, hhd, hsp⟩ := split_decomp (psi (succ s) z z) y
  obtain ⟨hi1, lo1, rfl, hge1, hhd1, hsp1⟩ := split_decomp (psi (succ s) z z) y1
  have hhiE : hiOf s (app hi lo) = hi := by unfold hiOf; rw [hsp]
  have hloE : loOf s (app hi lo) = lo := by unfold loOf; rw [hsp]
  have hhiE1 : hiOf s (app hi1 lo1) = hi1 := by unfold hiOf; rw [hsp1]
  have hloE1 : loOf s (app hi1 lo1) = lo1 := by unfold loOf; rw [hsp1]
  rw [omega_big' ha hE, hhiE, hloE]
  by_cases hlo : lo = z
  · subst hlo
    rw [if_pos rfl]
    simp only [app_z_right] at hl hu hyz hys ⊢
    rw [fsD_psi hyz hys]
    by_cases hE1 : psi s (app hi1 lo1) z < E0
    · rw [omega_small hE1]
      obtain ⟨rfl, hb⟩ := below_E0 hE1
      rw [psi_lt_psi_z_iff]
      exact Or.inr ⟨rfl, lt_trans hl (lt_psi_z_self hb ha1)⟩
    · rw [omega_big' ha1 hE1, hhiE1, hloE1, psi_lt_psi_z_iff]
      refine Or.inr ⟨rfl, lt_of_lt_of_le hl ?_⟩
      by_cases hlo1 : lo1 = z
      · subst hlo1; rw [if_pos rfl]
      · rw [if_neg hlo1]
        apply app_le_app_left
        have := split_lo_lt ha1 (by rw [hsp1]; exact hlo1)
        rw [hsp1] at this
        exact le_of_lt this
  · rw [if_neg hlo]
    obtain ⟨rfl, hlo1⟩ := hi_keep' hge hhd hsp hsp1 hlo hl hu
    have hne1 : psi s (app hi1 lo) z ≠ one := by
      intro h; unfold one at h
      obtain ⟨-, h2, -⟩ := T.psi.inj h
      exact hyz h2
    rw [fsD_psi (by intro he; have h2 := (app_eq_z he).2; cases h2)
      (by rw [isSucc_app _ (by simp)]; exact isSucc_psi_nz hne1), fsD_app hi1 (by simp), fsD_psi hyz hys]
    by_cases hE1 : psi s (app hi1 lo1) z < E0
    · rw [omega_small hE1]
      obtain ⟨rfl, hb⟩ := below_E0 hE1
      have hiz : hi1 = z := by
        cases hi1 with
        | z => rfl
        | psi u w c =>
          exfalso
          apply hge1 (psi u w z) (by simp [summands])
          have h1 : psi u w z ≤ app (psi u w c) lo1 := by
            simp only [app_psi]; exact psi_le_psi_rest (z_le _)
          have h2 : psi u w z < Om one := lt_of_le_of_lt h1 hb
          simpa [Om, succ] using h2
      subst hiz
      simp only [app_z] at hl ⊢
      rw [psi_lt_psi_z_iff]; exact Or.inr ⟨rfl, psi_lt_psi_z_iff.mpr (Or.inr ⟨rfl, hl⟩)⟩
    · rw [omega_big' ha1 hE1, hhiE1, hloE1, if_neg hlo1, psi_lt_psi_z_iff]
      refine Or.inr ⟨rfl, app_lt_app_left _ ?_⟩
      rw [psi_lt_psi_z_iff]; exact Or.inr ⟨rfl, hl⟩

/-- **The strict lower bound through one `ω` layer** (any `η`): `X' = B ++ R` with `fsD(a, η)` strictly below
the head of `R`, and `R ≤ a`. -/
theorem omega_lb_strict {η B R s y : T} (hys : isSucc y = false) (hne : psi s y z ≠ one)
    (hX : isOT (app B (psi s y z)) = true) (hX' : isOT (app B R) = true)
    (hl : fsD (psi s y z) η < head R) (hu : R ≤ psi s y z) :
    fsD (omega (app B (psi s y z))) η < omega (app B R) := by
  have hhR : head R ≤ R := by
    cases R with
    | z => exact le_refl _
    | psi a1 b1 c1 => exact psi_le_psi_rest (z_le _)
  have hlR : fsD (psi s y z) η < R := lt_of_lt_of_le hl hhR
  have hXz : app B (psi s y z) ≠ z := fun h => by have := (app_eq_z h).2; cases this
  have hXs : isSucc (app B (psi s y z)) = false := by
    rw [isSucc_app B (by simp)]; exact isSucc_psi_nz hne
  have hXl : fsD (app B (psi s y z)) η < app B R := by
    rw [fsD_app B (by simp)]; exact app_lt_app_left B hlR
  have hXu : app B R ≤ app B (psi s y z) := app_le_app_left B hu
  by_cases hE : app B (psi s y z) < E0
  · have hE' : app B R < E0 := lt_of_le_of_lt hXu hE
    rw [omega_small hE, omega_small hE', fsD_psi hXz hXs, psi_lt_psi_z_iff]
    exact Or.inr ⟨rfl, hXl⟩
  · cases B with
    | psi σ β B0 =>
      simp only [app_psi] at hX hX' hXz hXs hXl hXu hE ⊢
      have hE' : ¬ psi σ β (app B0 R) < E0 := by
        intro h
        obtain ⟨rfl, hb⟩ := below_E0 h
        apply hE; unfold E0; rw [T.psi_lt_psi]; exact Or.inr (Or.inl ⟨rfl, hb⟩)
      have hcz : app B0 (psi s y z) ≠ z := fun h => by have := (app_eq_z h).2; cases this
      have hcs : isSucc (app B0 (psi s y z)) = false := by
        rw [isSucc_app B0 (by simp)]; exact isSucc_psi_nz hne
      rw [omega_big' hX hE, omega_big' hX' hE']
      by_cases hlo : loOf σ β = z
      · rw [if_pos hlo, if_pos hlo]
        rw [fsD_psi (by intro he; exact hcz (app_eq_z he).2) (by rw [isSucc_app _ hcz]; exact hcs),
          fsD_app _ hcz, fsD_app B0 (by simp), psi_lt_psi_z_iff]
        exact Or.inr ⟨rfl, app_lt_app_left _ (app_lt_app_left _ hlR)⟩
      · rw [if_neg hlo, if_neg hlo]
        rw [fsD_psi (by intro he; have h2 := (app_eq_z he).2; cases h2)
          (by rw [isSucc_app _ (by simp)]; exact hXs), fsD_app _ (by simp), psi_lt_psi_z_iff]
        exact Or.inr ⟨rfl, app_lt_app_left _ hXl⟩
    | z =>
      simp only [app_z] at hX hX' hXz hXs hXl hXu hE ⊢
      by_cases hyz : y = z
      · subst hyz
        have hfix : omega (psi s z z) = psi s z z := omega_fix_nolo hX hE (by simp [loOf, split])
        rw [hfix]
        exact lt_of_lt_of_le hlR (T2SrcLeaf.self_le_omega hX')
      · have hfa : fsD (psi s y z) η = psi s (fsD y η) z := fsD_psi hyz hys η
        cases R with
        | z => exact absurd hlR (T.not_lt_z _)
        | psi s1 y1 c1 =>
          simp only [head] at hl
          rw [hfa, psi_lt_psi_z_iff] at hl
          rw [psi_le_psi_z_iff] at hu
          have hhead : s1 = s ∧ fsD y η < y1 ∧ y1 ≤ y := by
            rcases hl with h1 | ⟨rfl, h1⟩
            · rcases hu with h2 | ⟨rfl, _⟩ | ⟨rfl, _, _⟩
              · exact absurd (lt_trans h1 h2) (lt_irrefl _)
              · exact absurd h1 (lt_irrefl _)
              · exact absurd h1 (lt_irrefl _)
            · rcases hu with h2 | ⟨_, h2⟩ | ⟨_, h2, _⟩
              · exact absurd h2 (lt_irrefl _)
              · exact ⟨rfl, h1, le_of_lt h2⟩
              · exact ⟨rfl, h1, le_of_eq h2⟩
          obtain ⟨rfl, hl1, hu1⟩ := hhead
          have ha1 : isOT (psi s1 y1 z) = true := isOT_head hX'
          refine lt_of_lt_of_le (omega_lb_single_strict hyz hys hX ha1 hl1 hu1 hE) ?_
          exact omega_le_omegaO ha1 hX' (psi_le_psi_rest (z_le _))

end Ytosk.LB

#print axioms Ytosk.LB.omega_lb
#print axioms Ytosk.LB.omega_arg_not_succ
#print axioms Ytosk.LB.step_lb_strict
#print axioms Ytosk.LB.omega_lb_strict
