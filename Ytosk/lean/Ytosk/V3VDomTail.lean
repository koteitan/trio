import Ytosk.V3TopQR

namespace Ytosk.VDomP
open T Classical

/-- The prefix of the left summand retained by `add`. -/
def keep : T → T → T
  | z, _ => z
  | psi a b c, z => psi a b c
  | psi a b c, psi d e f =>
    if psi a b z < psi d e z then z else psi a b (keep c (psi d e f))

theorem add_eq_app_keep : ∀ x y : T, add x y = app (keep x y) y
  | z, _ => rfl
  | psi a b c, z => by simp [keep]
  | psi a b c, psi d e f => by
    rw [add_psi_psi, keep]
    split
    · rfl
    · rw [app_psi, add_eq_app_keep c (psi d e f)]

def Prefix (p x : T) : Prop := ∃ t, x = app p t

theorem keep_prefix : ∀ x y : T, Prefix (keep x y) x
  | z, _ => ⟨z, rfl⟩
  | psi a b c, z => ⟨z, by simp [keep]⟩
  | psi a b c, psi d e f => by
    rw [keep]
    split
    · exact ⟨psi a b c, rfl⟩
    · obtain ⟨t, ht⟩ := keep_prefix c (psi d e f)
      exact ⟨t, by simp only [app_psi]; rw [← ht]⟩

theorem Prefix.comps {p x u g : T} (h : Prefix p x) (hg : g ∈ comps u p) : g ∈ comps u x := by
  obtain ⟨t, rfl⟩ := h
  rw [comps_app]
  exact List.mem_append_left _ hg

/-- A smaller right summand retains at least as much of the left prefix. -/
theorem keep_mono : ∀ (x : T) {R S : T}, head R ≤ head S → Prefix (keep x S) (keep x R)
  | z, _, _, _ => ⟨z, rfl⟩
  | psi a b c, z, S, _ => by simpa only [keep] using keep_prefix (psi a b c) S
  | psi a b c, psi d e f, z, h => by
    have hz : psi d e z ≤ z := h
    exact False.elim ((not_le.mpr (T.z_lt_psi d e z)) hz)
  | psi a b c, psi d e f, psi v w t, h => by
    change psi d e z ≤ psi v w z at h
    rw [keep, keep]
    by_cases hs : psi a b z < psi v w z
    · rw [if_pos hs]
      exact ⟨keep (psi a b c) (psi d e f), rfl⟩
    · have hr : ¬ psi a b z < psi d e z := fun hl => hs (lt_of_lt_of_le hl h)
      rw [if_neg hs, if_neg hr]
      obtain ⟨Y, hY⟩ := keep_mono c (R := psi d e f) (S := psi v w t) h
      exact ⟨Y, by simp only [app_psi]; rw [← hY]⟩

/-- Every component from the retained prefix of `f(s)` survives in `f(a)` when `V ≤ a ≤ s`. -/
theorem retained_comps {V V' a s u g : T}
    (hV : isOT V = true) (hV' : isOT V' = true) (hVV : V < V')
    (ha : isOT a = true) (hs : isOT s = true) (hVa : V ≤ a) (has : a ≤ s)
    (hg : g ∈ comps u (keep V' (sh V V' (sub s V)))) :
    g ∈ comps u (shf V V' a) := by
  have hsub : sub a V ≤ sub s V := by
    rcases (le_iff _ _).mp has with h | h
    · exact le_of_lt (sub_lt_sub hV ha hs hVa h)
    · rw [h]
  have hsh := sh_le_sh hV hV' (le_of_lt hVV) (isOT_sub_sfx ha V) (isOT_sub_sfx hs V) hsub
  have hheads : head (sh V V' (sub a V)) ≤ head (sh V V' (sub s V)) := by
    rcases (le_iff _ _).mp hsh with hlt | he
    · exact head_le_of_lt hlt
    · rw [he]
  have hp := keep_mono V' (R := sh V V' (sub a V)) (S := sh V V' (sub s V)) hheads
  unfold shf
  rw [add_eq_app_keep, comps_app]
  exact List.mem_append_left _ (hp.comps hg)

end Ytosk.VDomP

namespace Ytosk
open T Classical

/-- `VDomN` only off the retained prefix and above the own substitution level.
The extra component lies in the shifted tail of `f(s)`, not in its retained prefix. -/
def VDomTailN (V V' a : T) (Lv : List T) (cv u : T) : Prop :=
  V < a → ∀ s y, cv = psi s y z → V < s →
    lt (sh V V' (spArg a z (sumN Lv))) (sh V V' y) = true →
    lt (psi (shf V V' a) z z) (psi (shf V V' s) (sh V V' y) z) = true →
    (split (sh V V' y) (psi (succ (shf V V' s)) z z)).1 ≠ z →
    ∀ g ∈ comps u V', g ∈ comps u (sh V V' (sub s V)) →
      g ∉ comps u (VDomP.keep V' (sh V V' (sub s V))) →
      g ≤ psi (shf V V' s) z z ∨
        (g ≤ sh V V' (spArg a z (sumN Lv)) ∨
          (u ≠ shf V V' a ∧ g ≤ app (sh V V' (spArg a z (sumN Lv))) (psi (shf V V' s) z z))) ∨
        ∃ d ∈ comps u (shf V V' a), g ≤ d

/-- The residual is a restriction of `VDomN`, with the same conclusions. -/
theorem vDomTailN_of_N {V V' a : T} {Lv : List T} {cv u : T}
    (h : VDomN V V' a Lv cv u) : VDomTailN V V' a Lv cv u := by
  intro _ s y hcv hVs h1 h2 hhi g hg ht _
  apply h s y hcv hVs h1 h2 hhi g hg
  unfold shf
  rw [VDomP.add_eq_app_keep, comps_app]
  exact List.mem_append_right _ ht

/-- At `a = V`, every component is already a component of `f(a) = V'`. -/
theorem vDomN_self (V V' : T) (Lv : List T) (cv u : T) : VDomN V V' V Lv cv u := by
  intro s y _ _ _ _ _ g hg _
  exact Or.inr (Or.inr ⟨g, by simpa only [shf_self] using hg, le_refl _⟩)

/-- The own-level and retained-prefix cases need no residual. -/
theorem vDomN_of_tail {V V' a : T} {Lv : List T} {cv u : T}
    (hV : isOT V = true) (hV' : isOT V' = true) (hVV : V < V')
    (ha : isOT a = true) (hVa : V ≤ a) (hcvot : isOT cv = true)
    (h : VDomTailN V V' a Lv cv u) : VDomN V V' a Lv cv u := by
  by_cases he : a = V
  · subst a
    exact vDomN_self V V' Lv cv u
  have hVat : V < a := lt_of_le_of_ne hVa (Ne.symm he)
  intro s y hcv hVs h1 h2 hhi g hg hfg
  have hs : isOT s = true := isOT_sub (by rw [← hcv]; exact hcvot)
  have hfas : shf V V' a ≤ shf V V' s := by
    change psi (shf V V' a) z z < psi (shf V V' s) (sh V V' y) z at h2
    rw [T.psi_lt_psi] at h2
    rcases h2 with hh | ⟨hh, _⟩ | ⟨hh, _, _⟩
    · exact le_of_lt hh
    · rw [hh]
    · rw [hh]
  have has : a ≤ s := by
    apply le_of_not_gt
    intro hsa
    exact (not_lt.mpr hfas) (shf_lt_shf hV hV' (le_of_lt hVV) hs ha (le_of_lt hVs) hsa)
  by_cases hp : g ∈ comps u (VDomP.keep V' (sh V V' (sub s V)))
  · exact Or.inr (Or.inr ⟨g, VDomP.retained_comps hV hV' hVV ha hs hVa has hp, le_refl _⟩)
  · have ht : g ∈ comps u (sh V V' (sub s V)) := by
      unfold shf at hfg
      rw [VDomP.add_eq_app_keep, comps_app] at hfg
      exact (List.mem_append.mp hfg).resolve_left hp
    exact h hVat s y hcv hVs h1 h2 hhi g hg ht hp

end Ytosk

#print axioms Ytosk.VDomP.retained_comps
#print axioms Ytosk.vDomN_self
#print axioms Ytosk.vDomN_of_tail

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 G

/-- Restrict the VDom residual to components outside the retained prefix at actual copy frames. -/
theorem t2VRAK_vDomN_of_tail {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) (hz : col M (M.length - 1) ≠ (0, 0, 0))
    (h2 : TRIO.srow M (M.length - 1) = 2) (h : T2VRAK VDomTailN M) : T2VRAK VDomN M := by
  have hCR := t2CopyResV3 C.std C.ne (coreW C.S C.I) hz h2
  intro r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV
  obtain ⟨_, _, hV', hVV⟩ := hCR r L hlen hr n hn σ ρP hCN hCP hGP
  have hrP : r < (G2 M r L (n - 1)).length := Nat.lt_of_le_of_lt hri hi
  have hVa := v_le_of_le1 (vMono1_of hCP hGP) (i + 1) r i (Nat.lt_succ_self i) hg
  have hc : c ∈ CL (G2 M r L (n - 1)) i := by rw [hCL]; simp
  exact vDomN_of_tail (hGP.ot_v r hrP) hV' hVV (hGP.ot_v i hi) hVa
    (hGP.ot_o c (mem_children (cl_mem_children hc)).2)
    (h r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV)

end Ytosk.V3Main.SeedPF

#print axioms Ytosk.V3Main.SeedPF.t2VRAK_vDomN_of_tail

#print axioms Ytosk.vDomTailN_of_N
