/-
**t = 2: the second field of `KAG2P` restricted to `s − a` (agent CpV, 2026-11-15).**

Second field (`KG2`): for `cv = ψ_s(y)`, `V < s`, every component `g` at a moving position of `s − V` is `≤ Ω_s`,
`≤ B`, or below a component at a moving position of `a − V`.

For standard `V ≤ a ≤ s`: `s = a + (s − a)` and `s − V = (a − V) + (s − a)` (`add_sub_cancel'`, `sub_add_dist`).
A moving component of `(a − V) + (s − a)` is a moving component of `a − V` (the third alternative, with `d = g`) or of
`s − a` (`compsAN_add`). So only the moving components of `s − a` are left: the residual `KG3`.
When `a ≤ s` fails, `KG3` keeps the statement for `s − V`.
`KG3` is a restriction of `KG2` (`kG3_of_kG2`).
-/
import Ytosk.V3ACpVKA

namespace Ytosk.ACpV

open T Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- More fuel keeps the moving components. -/
theorem compsAN_mono (V u : T) : ∀ (n : Nat) {t g : T}, g ∈ compsAN V u n t → g ∈ compsAN V u (n + 1) t
  | 0, _, _, h => by simp [compsAN] at h
  | n + 1, z, _, h => by simp [compsAN] at h
  | n + 1, psi s y c, g, h => by
    simp only [compsAN, List.mem_append] at h ⊢
    rcases h with h | h
    · left
      by_cases hc : ¬ lt s u = true ∧ lt V s = true
      · rw [if_pos hc] at h ⊢
        simp only [List.mem_cons, List.mem_append] at h ⊢
        rcases h with rfl | h | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (compsAN_mono V u n h))
        · exact Or.inr (Or.inr (compsAN_mono V u n h))
      · rw [if_neg hc] at h; simp at h
    · exact Or.inr (compsAN_mono V u n h)

/-- A moving component of the tail is a moving component of the term. -/
theorem compsAN_tail (V u : T) {n : Nat} {s y c g : T} (h : g ∈ compsAN V u n c) :
    g ∈ compsAN V u (n + 1) (psi s y c) := by
  simp only [compsAN, List.mem_append]; exact Or.inr h

/-- **A moving component of `X + Y`** is a moving component of `X` or of `Y`. -/
theorem compsAN_add (V u : T) (Y : T) : ∀ (X : T) (n : Nat) {g : T}, g ∈ compsAN V u n (add X Y) →
    (∃ m, g ∈ compsAN V u m X) ∨ (∃ m, g ∈ compsAN V u m Y)
  | z, n, g, h => by
    rw [add_z_left] at h; exact Or.inr ⟨n, h⟩
  | psi a b c, n, g, h => by
    cases Y with
    | z => rw [add_z_right] at h; exact Or.inl ⟨n, h⟩
    | psi d e f =>
      rw [add_psi_psi] at h
      by_cases hlt : psi a b z < psi d e z
      · rw [if_pos hlt] at h; exact Or.inr ⟨n, h⟩
      · rw [if_neg hlt] at h
        cases n with
        | zero => simp [compsAN] at h
        | succ n =>
          simp only [compsAN, List.mem_append] at h
          rcases h with h | h
          · left
            refine ⟨n + 1, ?_⟩
            simp only [compsAN, List.mem_append]
            exact Or.inl h
          · rcases compsAN_add V u (psi d e f) c n h with ⟨m, hm⟩ | hr
            · exact Or.inl ⟨m + 1, compsAN_tail V u hm⟩
            · exact Or.inr hr

/-- A moving component of `Y` is a moving component of `P ++ Y`. -/
theorem compsAN_app_right (V u : T) (Y : T) : ∀ (P : T) {n : Nat} {g : T}, g ∈ compsAN V u n Y →
    ∃ m, g ∈ compsAN V u m (app P Y)
  | z, n, g, h => ⟨n, by simpa using h⟩
  | psi a b P, n, g, h => by
    obtain ⟨m, hm⟩ := compsAN_app_right V u Y P h
    exact ⟨m + 1, by rw [app_psi]; exact compsAN_tail V u hm⟩

/-- **The residual of the second field**: for `a ≤ s`, only the moving components of `s − a`; otherwise the
statement for `s − V` as before. -/
def KG3 (V a : T) (Lv : List T) (cv u : T) : Prop :=
  ∀ s y, cv = psi s y z → V < s →
    (a ≤ s → ∀ n, ∀ g ∈ compsAN V u n (sub s a),
      g ≤ psi s z z ∨ g ≤ spArg a z (sumN Lv) ∨ ∃ m, ∃ d ∈ compsAN V u m (sub a V), g ≤ d) ∧
    (¬ a ≤ s → ∀ n, ∀ g ∈ compsAN V u n (sub s V),
      g ≤ psi s z z ∨ g ≤ spArg a z (sumN Lv) ∨ ∃ m, ∃ d ∈ compsAN V u m (sub a V), g ≤ d)

/-- **The second field from `KG3`.** -/
theorem kG2_of_kG3 {V a : T} {Lv : List T} {cv u : T} (hV : isOT V = true) (ha : isOT a = true)
    (hcv : isOT cv = true) (hVa : V ≤ a) (h : KG3 V a Lv cv u) : KG2 V a Lv cv u := by
  intro s y hsy hVs n g hg
  by_cases has : a ≤ s
  · have hs : isOT s = true := by rw [hsy] at hcv; exact isOT_sub hcv
    have he : sub s V = add (sub a V) (sub s a) := by
      have h1 : add a (sub s a) = s := add_sub_cancel' ha hs has
      have h2 := sub_add_dist (sub s a) hV ha hVa
      rw [h1] at h2
      exact h2
    rw [he] at hg
    rcases compsAN_add V u (sub s a) (sub a V) n hg with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact Or.inr (Or.inr ⟨m, g, hm, le_refl _⟩)
    · exact (h s y hsy hVs).1 has m g hm
  · exact (h s y hsy hVs).2 has n g hg

/-- `KG3` is a restriction of `KG2`. -/
theorem kG3_of_kG2 {V a : T} {Lv : List T} {cv u : T} (hV : isOT V = true) (ha : isOT a = true)
    (hcv : isOT cv = true) (hVa : V ≤ a) (h : KG2 V a Lv cv u) : KG3 V a Lv cv u := by
  intro s y hsy hVs
  refine ⟨fun has n g hg => ?_, fun _ n g hg => h s y hsy hVs n g hg⟩
  have hs : isOT s = true := by rw [hsy] at hcv; exact isOT_sub hcv
  have he : sub s V = add (sub a V) (sub s a) := by
    have h1 : add a (sub s a) = s := add_sub_cancel' ha hs has
    have h2 := sub_add_dist (sub s a) hV ha hVa
    rw [h1] at h2
    exact h2
  obtain ⟨P, hP, _⟩ := add_eq_app_prefix (sub a V) (sub s a)
  obtain ⟨m, hm⟩ := compsAN_app_right V u (sub s a) P hg
  exact h s y hsy hVs m g (by rw [he, hP]; exact hm)

/-- **The hypothesis `hAGP` of `translation_order_res30`** from the root edge `KAEdge` and `KG3`. -/
theorem t2VRAK_KAG2P_of_edge3
    (hE : V3Main.T2AtV3 (fun M _ => T2VRAK (fun V V' _ _ _ u => KAEdge V V' u) M))
    (hG : V3Main.T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => KG3 V a Lv cv u) M)) :
    V3Main.T2AtV3 (fun M _ => T2VRAK V3Main.SeedPF.KAG2P M) := by
  refine t2VRAK_KAG2P_of_edge hE ?_
  intro M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV
  have hrP : r < (G2 M r L (n - 1)).length := Nat.lt_of_le_of_lt hri hi
  have hVa : ρP.v r ≤ ρP.v i := v_le_of_le1 (vMono1_of hCP hGP) (i + 1) r i (Nat.lt_succ_self i) hg
  have hcP : c < (G2 M r L (n - 1)).length :=
    (mem_children (cl_mem_children (by rw [hCL]; simp))).2
  exact kG2_of_kG3 (hGP.ot_v r hrP) (hGP.ot_v i hi) (hGP.ot_o c hcP) hVa
    (hG M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV)

#print axioms kG2_of_kG3
#print axioms kG3_of_kG2
#print axioms t2VRAK_KAG2P_of_edge3

end Ytosk.ACpV
