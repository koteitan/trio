/-
**t = 2, class upg: one step of `σ` on the equations of the evaluator (2026-11-15, agent LbU).**

`σ = sh V V'`, `f = shf V V'`. If a valuation `ν'` is `σ ∘ ν` at the inputs of a frame (`f` for the subscripts),
the right side of the frame for `ν'` is `σ` (resp. `f`) of the right side for `ν`:
- `oRhs_sh`       : an `o` frame with subscript above `V`,
- `oRhs_sh_top`   : the `o` frame at the level `V` whose summands are at least `Ω_{V'+1}`,
- `vRhs_sh_upg`, `vRhs_sh_bump` : the two `v` frames (the row-1 parent is given by an absorption hypothesis),
- `bumpTerm_sh`   : a bump term.
Term lemmas: `add_succ_absorb` (`(V + 1) + W = V + W` for a single `W ≠ 1`), `spArg_lev` (the level of `spArg`
does not matter above `Ω_{V'+1}`), `fsD_add_w_le` (`fsD(V + ω, k) ≤ V + k`), the iterate `shfIt` of `f`.
-/
import Ytosk.V3ALbUFix

namespace Ytosk.ALbU
open T Classical Ytosk Ytosk.LB Ytosk.WfQrL1 Ytosk.V3Main Ytosk.V3Main.SeedPF WfExQ1 WfExQ2 G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The iterate `f^m(s)` of `f = shf V V'`. -/
def shfIt (V V' s : T) : Nat → T
  | 0 => s
  | m + 1 => shf V V' (shfIt V V' s m)

/-- `(V + 1) + W = V + W` for a single `W ≠ 1`. -/
theorem add_succ_absorb {V W : T} (hV : isOT V = true) (hW : ∃ a b, W = psi a b z ∧ W ≠ one) :
    add (succ V) W = add V W := by
  obtain ⟨a, b, rfl, hne⟩ := hW
  rw [← add_one_eq_succ hV, add_assoc']
  congr 1
  apply add_eq_right_of_head_lt
  show one < psi a b z
  rcases (le_iff _ _).mp (one_le_of_ne_z (t := psi a b z) (by simp)) with h | h
  · exact h
  · exact absurd h.symm hne

/-- The level of `spArg` does not matter when every summand is at least `Ω_{V'+1}` (`V < V'`). -/
theorem spArg_lev {V V' : T} (hVV : V < V') : ∀ (S b : T), (∀ q ∈ summands S, ¬ q < Om (succ V')) →
    spArg V b S = spArg V' b S
  | z, b, _ => rfl
  | psi s y c, b, h => by
    rw [spArg_cons, spArg_cons]
    have hs : V' < s := by
      have h0 := h (psi s y z) (by simp [summands])
      rcases lt_trichotomy' s (succ V') with h1 | h1 | h1
      · exact absurd (psi_lt_psi_z_iff.mpr (Or.inl h1)) h0
      · rw [h1]; exact lt_succ_self V'
      · exact lt_trans (lt_succ_self V') h1
    have e : step V b s y c = step V' b s y c := by
      unfold step
      have h1 : lt (psi V z z) (psi s y c) = true :=
        T.psi_lt_psi.mpr (Or.inl (lt_trans hVV hs))
      have h2 : lt (psi V' z z) (psi s y c) = true := T.psi_lt_psi.mpr (Or.inl hs)
      rw [h1, h2]
    rw [e]
    exact spArg_lev hVV c _ (fun q hq => h q (by simp [summands, hq]))

theorem mulT_one_natT : ∀ n, mulT one n = natT n
  | 0 => rfl
  | n + 1 => by
    show app one (mulT one n) = psi z z (natT n)
    rw [mulT_one_natT n]; rfl

/-- `fsD(ω, k) = k`. -/
theorem fsD_w (k : Nat) : fsD (psi z one z) (natT k) = natT k := by
  have h1 : (one = z) = False := by simp [one]
  have h2 : isSucc one = true := rfl
  unfold fsD
  simp only [h1, if_false, h2, if_true]
  show mulT (psi z (init one) z) (count (natT k)) = natT k
  rw [count_natT]
  exact mulT_one_natT k

theorem natT_le_app : ∀ (j : Nat) (c : T) (k : Nat), j ≤ k → natT j ≤ app c (natT k)
  | 0, _, _, _ => z_le _
  | j + 1, z, k, h => natT_le h
  | j + 1, psi a b c, k, h => by
    show psi z z (natT j) ≤ psi a b (app c (natT k))
    by_cases ha : a = z
    · subst ha
      by_cases hb : b = z
      · subst hb
        have ih := natT_le_app j c k (by omega)
        rcases (le_iff _ _).mp ih with h' | h'
        · exact le_of_lt (T.psi_lt_psi.mpr (Or.inr (Or.inr ⟨rfl, rfl, h'⟩)))
        · rw [h']
      · apply le_of_lt
        rw [T.psi_lt_psi]
        refine Or.inr (Or.inl ⟨rfl, ?_⟩)
        cases b with
        | z => exact absurd rfl hb
        | psi _ _ _ => exact T.z_lt_psi _ _ _
    · apply le_of_lt
      rw [T.psi_lt_psi]
      left
      cases a with
      | z => exact absurd rfl ha
      | psi _ _ _ => exact T.z_lt_psi _ _ _

/-- `fsD(V + ω, k) ≤ V + k` (`add` may absorb a finite tail of `V`). -/
theorem fsD_add_w_le : ∀ (V : T) (k : Nat), fsD (add V (psi z one z)) (natT k) ≤ app V (natT k)
  | z, k => by
    show fsD (psi z one z) (natT k) ≤ natT k
    rw [fsD_w]
  | psi a b c, k => by
    rw [add_psi_psi]
    by_cases h : psi a b z < psi z one z
    · rw [if_pos h, fsD_w]
      exact natT_le_app k (psi a b c) k (le_refl _)
    · rw [if_neg h]
      have hne : add c (psi z one z) ≠ z := by
        intro h0
        have := last_add_single (s := z) (y := one) c
        rw [h0] at this
        simp [last] at this
      show fsD (app (psi a b z) (add c (psi z one z))) (natT k) ≤ app (psi a b z) (app c (natT k))
      rw [fsD_app _ hne]
      exact app_le_app_left _ (fsD_add_w_le c k)

section
variable {V V' : T} (hV : isOT V = true) (hV' : isOT V' = true) (hVV : V < V')
include hV hV' hVV

theorem shIt_fix {t : T} (h : sh V V' t = t) : ∀ m, shIt V V' t m = t
  | 0 => rfl
  | m + 1 => by
    show sh V V' (shIt V V' t m) = t
    rw [shIt_fix h m, h]

theorem shfIt_fix {s : T} (h : shf V V' s = s) : ∀ m, shfIt V V' s m = s
  | 0 => rfl
  | m + 1 => by
    show shf V V' (shfIt V V' s m) = s
    rw [shfIt_fix h m, h]

theorem isOT_shfIt {s : T} (hs : isOT s = true) : ∀ m, isOT (shfIt V V' s m) = true
  | 0 => hs
  | m + 1 => isOT_shf hV hV' hVV (isOT_shfIt hs m)

theorem lt_shfIt {s : T} (hs : isOT s = true) (h : V < s) : ∀ m, V < shfIt V V' s m
  | 0 => h
  | m + 1 => lt_trans hVV (lt_shf hV hV' (le_of_lt hVV) (isOT_shfIt hV hV' hVV hs m) (lt_shfIt hs h m))

/-- **The `o` frame under `σ`** (subscript above `V`). -/
theorem oRhs_sh {M : Mat} {ν ν' : Valn} {i : Nat}
    (hv : ν'.v i = shf V V' (ν.v i)) (hVv : V < ν.v i) (hvo : isOT (ν.v i) = true)
    (hc : ∀ d ∈ children M i, cnt M ν' i d = sh V V' (cnt M ν i d))
    (hco : ∀ d ∈ children M i, isOT (cnt M ν i d) = true) :
    oRhs M ν' i = sh V V' (oRhs M ν i) := by
  unfold oRhs
  have hl : ∀ t ∈ (children M i).map (cnt M ν i), isOT t = true := fun t ht => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht; exact hco d hd
  rw [← sf_psi_sh_gt hV hV' hVV hvo (isOT_sumN _ hl) hVv, hv, sh_sumN hV hV' hVV hl, List.map_map]
  congr 3
  apply List.map_congr_left
  intro d hd
  exact hc d hd

/-- **The `o` frame at the level `V` under `σ`**, when the summands are at least `Ω_{V'+1}`. -/
theorem oRhs_sh_top {M : Mat} {ν ν' : Valn} {i : Nat}
    (hv : ν.v i = V) (hv' : ν'.v i = V)
    (hc : ∀ d ∈ children M i, cnt M ν' i d = sh V V' (cnt M ν i d))
    (hco : ∀ d ∈ children M i, isOT (cnt M ν i d) = true)
    (hq : ∀ q ∈ summands (sumN ((children M i).map (cnt M ν i))), ¬ q < Om (succ V')) :
    oRhs M ν i = psi V (spArg V z (sumN ((children M i).map (cnt M ν i)))) z ∧
    oRhs M ν' i = psi V (sh V V' (spArg V z (sumN ((children M i).map (cnt M ν i))))) z ∧
    ∀ q ∈ summands (sumN ((children M i).map (cnt M ν' i))), ¬ q < Om (succ V') := by
  have hl : ∀ t ∈ (children M i).map (cnt M ν i), isOT t = true := fun t ht => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht; exact hco d hd
  have hS := isOT_sumN _ hl
  have hS' : sumN ((children M i).map (cnt M ν' i)) =
      sh V V' (sumN ((children M i).map (cnt M ν i))) := by
    rw [sh_sumN hV hV' hVV hl, List.map_map]
    congr 1
    apply List.map_congr_left
    intro d hd
    exact hc d hd
  have hVw : V < succ V' := lt_trans hVV (lt_succ_self V')
  have hq' := summands_sh_ge hV hV' hVV hVw _ hS hq
  have hlev : ∀ q ∈ summands (sumN ((children M i).map (cnt M ν i))), lev q ≠ V := by
    intro q hq0 hl0
    obtain ⟨a, y, rfl⟩ := G.mem_summands_form hq0
    simp only [lev_psi] at hl0
    rw [hl0] at hq0
    exact hq _ hq0 (psi_lt_psi_z_iff.mpr (Or.inl hVw))
  refine ⟨?_, ?_, ?_⟩
  · unfold oRhs; rw [hv]; exact sf_psi_spArg hV hS
  · unfold oRhs
    rw [hv', hS', sf_psi_spArg hV (isOT_sh hV hV' hVV hS), spArg_lev hVV _ z hq']
    have h := sh_spArg hV hV' hVV hV (le_refl V) (b := z) rfl hS (Or.inr hlev)
    rw [shf_self, sh_z] at h
    rw [h]
  · rw [hS']; exact hq'

/-- **A bump term under `σ`.** -/
theorem bumpTerm_sh {M : Mat} {ν ν' : Valn} {i j : Nat}
    (ho : col M j = bump M i → ∀ k ∈ children M j, isOT (ν.o k) = true)
    (hk : col M j = bump M i → ∀ k ∈ children M j, ν'.o k = sh V V' (ν.o k)) :
    bumpTerm M ν' i j = sh V V' (bumpTerm M ν i j) := by
  unfold bumpTerm
  by_cases hb : col M j = bump M i
  · rw [if_pos hb, if_pos hb]
    have hl : ∀ t ∈ (children M j).map ν.o, isOT t = true := fun t ht => by
      obtain ⟨k, hk', rfl⟩ := List.mem_map.mp ht; exact ho hb k hk'
    rw [sh_omega hV hV' hVV (isOT_sumN _ hl), sh_sumN hV hV' hVV hl, List.map_map]
    congr 2
    apply List.map_congr_left
    intro k hk'
    exact hk hb k hk'
  · rw [if_neg hb, if_neg hb, sh_z]

/-- **The `v` frame with an upgrade under `f`.** -/
theorem vRhs_sh_upg {M : Mat} {ν ν' : Valn} {i k : Nat} (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i = 0)
    (hu : upg M i = some k)
    (hA : isOT (vOpt ν (par M 1 i)) = true) (hVA : V ≤ vOpt ν (par M 1 i))
    (hB : isOT (ν.v k) = true) (hVB : V < ν.v k)
    (hk : ν'.v k = shf V V' (ν.v k))
    (hp : add (vOpt ν' (par M 1 i)) (last (ν'.v k)) =
      add (shf V V' (vOpt ν (par M 1 i))) (last (ν'.v k))) :
    vRhs M ν' i = shf V V' (vRhs M ν i) := by
  unfold vRhs
  rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2, hu]
  simp only
  rw [← shf_add_last hV hV' hVV hA hB hVA hVB, hp, hk]

/-- **The `v` frame with a bump term under `f`.** -/
theorem vRhs_sh_bump {M : Mat} {ν ν' : Valn} {i : Nat} (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i ≠ 0)
    (hA : isOT (vOpt ν (par M 1 i)) = true) (hVA : V ≤ vOpt ν (par M 1 i))
    (hbo : ∀ j ∈ children M i, isOT (bumpTerm M ν i j) = true)
    (hb : ∀ j ∈ children M i, bumpTerm M ν' i j = sh V V' (bumpTerm M ν i j))
    (hp : ∀ W, (∃ a b, W = psi a b z ∧ W ≠ one) →
      add (vOpt ν' (par M 1 i)) W = add (shf V V' (vOpt ν (par M 1 i))) W) :
    vRhs M ν' i = shf V V' (vRhs M ν i) := by
  unfold vRhs
  rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2]
  have hl : ∀ t ∈ one :: (children M i).map (bumpTerm M ν i), isOT t = true := fun t ht => by
    rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht; exact hbo j hj
  have hl' : ∀ t ∈ (children M i).map (bumpTerm M ν i), isOT t = true := fun t ht =>
    hl t (List.mem_cons_of_mem _ ht)
  have hW := isOT_sumN _ hl
  have hmap : (children M i).map (bumpTerm M ν' i) =
      (children M i).map (sh V V' ∘ bumpTerm M ν i) := List.map_congr_left hb
  have hS' : sumN (one :: (children M i).map (bumpTerm M ν' i)) =
      sh V V' (sumN (one :: (children M i).map (bumpTerm M ν i))) := by
    rw [sh_sumN hV hV' hVV hl, List.map_cons, sh_one, List.map_map, hmap]
  rw [← shf_add_omega hV hV' hVV hA hW hVA, hS']
  obtain ⟨a, b, hab⟩ := omega_psi_form (sh V V' (sumN (one :: (children M i).map (bumpTerm M ν i))))
  have hne : omega (sh V V' (sumN (one :: (children M i).map (bumpTerm M ν i)))) ≠ one := by
    apply omega_ne_one
    exact sh_ne_z (sumN_one_cons_ne_z hl')
  rw [hp _ ⟨a, b, hab, hne⟩]

end

end Ytosk.ALbU

#print axioms Ytosk.ALbU.oRhs_sh
#print axioms Ytosk.ALbU.oRhs_sh_top
#print axioms Ytosk.ALbU.vRhs_sh_upg
#print axioms Ytosk.ALbU.vRhs_sh_bump
#print axioms Ytosk.ALbU.fsD_add_w_le
