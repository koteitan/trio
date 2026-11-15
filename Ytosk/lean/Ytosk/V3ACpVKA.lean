/-
**t = 2: the first field of `KAG2P` from the root edge (agent CpV, 2026-11-15).**

First field of `KAG2P` (`KA`): every component `d` of `a` at the level `u` is `≤ Ω_{f(a)}` or below a component of
`f(a) = V′ + σ(a − V)`.

`a = Q + (a − V)` where the summands of `Q` are summands of `V` (`sub_split`, for standard `V ≤ a`).
- A component of `a − V` is carried by `σ` (the induction of `kag_prefix_aux`, V3KAG2Prefix).
- A component of a summand `q` of `Q`: if `q` is a summand of `V′`, it is kept in `f(a) = V′ + (a − V)`
  (`q ≥` the head of `a − V`, `mem_summands_add_of_ge`). Otherwise `q` is a summand of `V` that is not a summand
  of `V′`, and the residual `KAEdge V V′ u` gives one of three things: the component is `≤ Ω_{V′} ≤ Ω_{f(a)}`; or
  the last summand `W` of `V′` is `ψ_V(y)`; or `q < W` and the component is below a component of `V′`.
  In the second case `q ≤ V < Ω_V ≤ W`, so `W` is kept in `f(a)` (the head of `a − V` is `≤ q < W`), and the
  component is a component of the subscript `V` of `W`. In the third case every summand of `V′` is `≥ W > q`,
  so all of `V′` is kept in `f(a)`.

`KAEdge` speaks of `V = v_P(r)`, `V′ = v_N(r + L)` and the level only; it does not mention the column `i`.
It holds trivially when `V` is an initial part of the summands of `V′`.
`t2VRAK_KAG2P_of_edge`: the hypothesis `hAGP` of `translation_order_res30` from `KAEdge` and the unchanged second
field `KG2` at the copy frames.
-/
import Ytosk.V3KAG2Prefix

namespace Ytosk.ACpV

open T Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **Residual (root edge)**: a component at the level `u` of a summand `q` of `V` that is not a summand of `V′`
is at most `Ω_{V′}`; or the last summand of `V′` has the subscript `V`; or `q` is below the last summand of `V′` and
the component is below a component of `V′`. -/
def KAEdge (V V' u : T) : Prop :=
  ∀ q ∈ summands V, q ∉ summands V' → ∀ g ∈ comps u q,
    g ≤ psi V' z z ∨ lev (last V') = V ∨ (q < last V' ∧ ∃ d ∈ comps u V', g ≤ d)

/-- Every summand of a standard term is at least its last summand. -/
theorem last_le_mem : ∀ {t p : T}, isOT t = true → p ∈ summands t → last t ≤ p
  | z, _, _, h => by simp [summands] at h
  | psi a b z, p, _, h => by
    simp only [summands, List.mem_cons] at h
    rcases h with rfl | h
    · exact le_refl _
    · simp at h
  | psi a b (psi a' b' c'), p, ht, h => by
    have hc : isOT (psi a' b' c') = true := isOT_rest ht
    have hlast : last (psi a b (psi a' b' c')) = last (psi a' b' c') := rfl
    rw [hlast]
    simp only [summands, List.mem_cons] at h
    rcases h with rfl | h
    · exact le_trans (last_le_head hc) (isOT_psi_iff.mp ht).2.2.2.1
    · exact last_le_mem hc (by simp only [summands, List.mem_cons]; exact h)

/-- The second field of `KAG2P`, unchanged. -/
def KG2 (V a : T) (Lv : List T) (cv u : T) : Prop :=
  ∀ s y, cv = psi s y z → V < s → ∀ n, ∀ g ∈ compsAN V u n (sub s V),
    g ≤ psi s z z ∨ g ≤ spArg a z (sumN Lv) ∨ ∃ m, ∃ d ∈ compsAN V u m (sub a V), g ≤ d

/-- `a = Q + (a − V)` and the summands of `Q` are summands of `V`. -/
theorem sub_split : ∀ {V a : T}, isOT V = true → isOT a = true → V ≤ a →
    ∃ Q, a = app Q (sub a V) ∧ ∀ q ∈ summands Q, q ∈ summands V
  | z, a, _, _, _ => ⟨z, by simp [sub_z_right], by simp [summands]⟩
  | psi d e f, z, _, _, h => absurd h (not_le_of_gt (T.z_lt_psi _ _ _))
  | psi d e f, psi a b c, hV, ha, h => by
    rw [sub_psi_psi]
    by_cases hh : psi d e z < psi a b z
    · rw [if_pos hh]; exact ⟨z, by simp, by simp [summands]⟩
    · rw [if_neg hh]
      obtain ⟨rfl, rfl, hfc⟩ := rest_le_of_le_head h hh
      obtain ⟨Q, hQ, hQV⟩ := sub_split (isOT_rest hV) (isOT_rest ha) hfc
      refine ⟨psi d e Q, by rw [app_psi, ← hQ], ?_⟩
      intro q hq
      simp only [summands, List.mem_cons] at hq ⊢
      rcases hq with rfl | hq
      · exact Or.inl rfl
      · exact Or.inr (hQV q hq)

/-- A summand of `W` that is not below the head of the added term is kept by `add`. -/
theorem mem_summands_add_of_ge {s y c q : T} : ∀ {W : T}, isOT W = true → q ∈ summands W →
    ¬ q < psi s y z → q ∈ summands (add W (psi s y c))
  | z, _, hq, _ => by simp [summands] at hq
  | psi a b c0, hW, hq, hge => by
    rw [add_psi_psi]
    by_cases hlt : psi a b z < psi s y z
    · exfalso
      have hqh : q ≤ psi a b z := summands_le_head hW q hq
      exact hge (lt_of_le_of_lt hqh hlt)
    · rw [if_neg hlt]
      simp only [summands, List.mem_cons] at hq ⊢
      rcases hq with rfl | hq
      · exact Or.inl rfl
      · exact Or.inr (mem_summands_add_of_ge (isOT_rest hW) hq hge)

/-- **Simultaneous component bounds for `σ` and `f`** from the root edge `KAEdge`. -/
theorem ka_aux {V V' u : T} (hV : isOT V = true) (hV' : isOT V' = true) (huV : u ≤ V)
    (hVV : V < V') (hE : KAEdge V V' u) : ∀ n,
    (∀ t, size t ≤ n → isOT t = true → ∀ d ∈ comps u t,
      d ≤ sh V V' t ∨ ∃ d' ∈ comps u (sh V V' t), d ≤ d') ∧
    (∀ a, size a ≤ n → isOT a = true → V ≤ a → ∀ d ∈ comps u a,
      d ≤ psi (shf V V' a) z z ∨ ∃ d' ∈ comps u (shf V V' a), d ≤ d') := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro t hn _ d hd
      cases t with
      | z => simp [comps] at hd
      | psi => simp [size] at hn
    · intro a hn _ _ d hd
      cases a with
      | z => simp [comps] at hd
      | psi => simp [size] at hn
  | succ n ih =>
    have hsh : ∀ t, size t ≤ n + 1 → isOT t = true → ∀ d ∈ comps u t,
        d ≤ sh V V' t ∨ ∃ d' ∈ comps u (sh V V' t), d ≤ d' := by
      intro t hn ht d hd
      cases t with
      | z => simp [comps] at hd
      | psi s y c =>
        have hsn : size s ≤ n := by simp [size] at hn; omega
        have hyn : size y ≤ n := by simp [size] at hn; omega
        have hcn : size c ≤ n := by simp [size] at hn; omega
        have hs := isOT_sub ht
        have hy := isOT_arg ht
        have hc := isOT_rest ht
        have hnew := isOT_sh hV hV' hVV ht
        by_cases hVs : V < s
        · have hsu : ¬ s < u := not_lt.mpr (le_trans huV (le_of_lt hVs))
          have hfu : ¬ shf V V' s < u := not_lt.mpr
            (le_trans huV (le_trans (le_of_lt hVV) (le_shf hV hV' (le_of_lt hVV) hs (le_of_lt hVs))))
          rw [sh_psi_gt hVs] at hnew ⊢
          simp only [comps, if_neg (show ¬ lt s u = true from hsu), List.mem_append, List.mem_cons] at hd
          rcases hd with (he | hd | hd) | hd
          · subst d
            exact Or.inr ⟨sh V V' y, comps_psi_mem_of hfu (Or.inl rfl), le_sh hV hV' (le_of_lt hVV) hy⟩
          · rcases ih.1 y hyn hy d hd with hle | ⟨d', hd', hle⟩
            · exact Or.inr ⟨sh V V' y, comps_psi_mem_of hfu (Or.inl rfl), hle⟩
            · exact Or.inr ⟨d', comps_psi_mem_of hfu (Or.inr (Or.inl hd')), hle⟩
          · rcases ih.2 s hsn hs (le_of_lt hVs) d hd with hle | ⟨d', hd', hle⟩
            · exact Or.inl (le_trans hle (psi_le_psi_anyG (le_refl _)))
            · exact Or.inr ⟨d', comps_psi_mem_of hfu (Or.inr (Or.inr (Or.inl hd'))), hle⟩
          · rcases ih.1 c hcn hc d hd with hle | ⟨d', hd', hle⟩
            · exact Or.inl (le_trans hle (le_of_lt (rest_lt hnew)))
            · exact Or.inr ⟨d', mem_comps_tail hd', hle⟩
        · rw [sh_psi_le hVs] at hnew ⊢
          simp only [comps, List.mem_append] at hd
          rcases hd with hhead | htail
          · right
            refine ⟨d, ?_, le_refl _⟩
            simp only [comps, List.mem_append]
            exact Or.inl hhead
          · rcases ih.1 c hcn hc d htail with hle | ⟨d', hd', hle⟩
            · exact Or.inl (le_trans hle (le_of_lt (rest_lt hnew)))
            · exact Or.inr ⟨d', mem_comps_tail hd', hle⟩
    refine ⟨hsh, ?_⟩
    intro a hn ha hVa d hd
    by_cases hlev : V < lev a
    · rw [shf_eq_sh hV hV' hVV hlev]
      rcases hsh a hn ha d hd with hle | hcomp
      · exact Or.inl (le_trans hle (le_of_lt (lt_Om_self _)))
      · exact Or.inr hcomp
    · have hhead := lev_le_of_le (head_sub_le ha V)
      have hlevsub : lev (sub a V) ≤ lev a := by
        have he : ∀ t : T, lev (head t) = lev t := by intro t; cases t <;> rfl
        simpa only [he] using hhead
      have hfix : sh V V' (sub a V) = sub a V :=
        sh_fix (isOT_sub_sfx ha V) (not_lt.mpr (le_trans hlevsub (le_of_not_gt hlev)))
      have hfa : shf V V' a = add V' (sub a V) := by
        show add V' (sh V V' (sub a V)) = add V' (sub a V)
        rw [hfix]
      obtain ⟨Q, hQ, hQV⟩ := sub_split hV ha hVa
      have hd' : d ∈ comps u Q ∨ d ∈ comps u (sub a V) := by
        have h1 : d ∈ comps u (app Q (sub a V)) := by rw [← hQ]; exact hd
        rw [comps_app] at h1
        exact List.mem_append.mp h1
      have hOm : psi V' z z ≤ psi (shf V V' a) z z := by
        rcases (le_iff _ _).mp (le_shf hV hV' (le_of_lt hVV) ha hVa) with h | h
        · exact psi_le_psi_of (Or.inl h)
        · rw [← h]
      rcases hd' with hdQ | hdA
      · obtain ⟨q, hq, hdq⟩ := comps_to_summand hdQ
        have happ : isOT (app Q (sub a V)) = true := by rw [← hQ]; exact ha
        have hge0 : head (sub a V) ≤ q := summand_ge_of_app happ hq
        by_cases hq' : q ∈ summands V'
        · right
          refine ⟨d, ?_, le_refl _⟩
          rw [hfa]
          cases hA : sub a V with
          | z => rw [add_z_right]; exact comps_of_mem_summands hq' hdq
          | psi s y c =>
            rw [hA] at hge0
            have hge : ¬ q < psi s y z := not_lt.mpr hge0
            exact comps_of_mem_summands (mem_summands_add_of_ge hV' hq' hge) hdq
        · rcases hE q (hQV q hq) hq' d hdq with hle | hlevW | ⟨hqW, d0, hd0, hdd0⟩
          · exact Or.inl (le_trans hle hOm)
          rotate_left
          · -- every summand of `V′` is above `q`, hence kept in `f(a)`
            right
            refine ⟨d0, ?_, hdd0⟩
            rw [hfa]
            cases hA : sub a V with
            | z => rw [add_z_right]; exact hd0
            | psi s y c =>
              rw [hA] at hge0
              obtain ⟨p, hp, hd0p⟩ := comps_to_summand hd0
              have hge : ¬ p < psi s y z :=
                not_lt.mpr (le_trans hge0 (le_trans (le_of_lt hqW) (last_le_mem hV' hp)))
              exact comps_of_mem_summands (mem_summands_add_of_ge hV' hp hge) hd0p
          · -- the last summand of `V′` is `ψ_V(y)`: it is kept in `f(a)` and its subscript carries the component
            right
            refine ⟨d, ?_, le_refl _⟩
            rw [hfa]
            have hV'ne : V' ≠ z := by
              intro h0; rw [h0] at hVV; exact T.not_lt_z V hVV
            have hWmem : last V' ∈ summands V' := last_mem_summands hV'ne
            obtain ⟨sw, yw, hW⟩ := last_psi_form hV'ne
            have hsw : sw = V := by rw [hW] at hlevW; exact hlevW
            rw [hW, hsw] at hWmem
            have hqW : q < psi V yw z :=
              lt_of_le_of_lt (le_trans (summands_le_head hV q (hQV q hq)) (Ytosk.head_le_self V))
                (lt_of_lt_of_le (lt_Om_self V) (psi_le_psi_anyG (le_refl _)))
            have hdV : d ∈ comps u V := comps_of_mem_summands (hQV q hq) hdq
            have hVu : ¬ V < u := not_lt.mpr huV
            have hdW : d ∈ comps u (psi V yw z) :=
              comps_psi_mem_of hVu (Or.inr (Or.inr (Or.inl hdV)))
            cases hA : sub a V with
            | z => rw [add_z_right]; exact comps_of_mem_summands hWmem hdW
            | psi s y c =>
              rw [hA] at hge0
              have hge : ¬ psi V yw z < psi s y z := not_lt.mpr (le_trans hge0 (le_of_lt hqW))
              exact comps_of_mem_summands (mem_summands_add_of_ge hV' hWmem hge) hdW
      · right
        refine ⟨d, ?_, le_refl _⟩
        rw [hfa]
        obtain ⟨P, hP, _⟩ := add_eq_app_prefix V' (sub a V)
        rw [hP, comps_app]
        exact List.mem_append_right _ hdA

/-- **The first field of `KAG2`** from the root edge. -/
theorem ka_of_edge {V V' a u : T} (hV : isOT V = true) (hV' : isOT V' = true) (ha : isOT a = true)
    (huV : u ≤ V) (hVa : V ≤ a) (hVV : V < V') (hE : KAEdge V V' u) :
    ∀ d ∈ comps u a, d ≤ psi (shf V V' a) z z ∨ ∃ d' ∈ comps u (shf V V' a), d ≤ d' :=
  (ka_aux hV hV' huV hVV hE (size a)).2 a (Nat.le_refl _) ha hVa

/-- `KAEdge` holds when `V` is an initial part of the summands of `V′`. -/
theorem kAEdge_of_prefix {V W u : T} : KAEdge V (app V W) u := by
  intro q hq hq'
  exact absurd (by rw [summands_app]; exact List.mem_append_left _ hq) hq'

/-- **The hypothesis `hAGP` of `translation_order_res30`** from the root edge `KAEdge` and the second field. -/
theorem t2VRAK_KAG2P_of_edge
    (hE : V3Main.T2AtV3 (fun M _ => T2VRAK (fun V V' _ _ _ u => KAEdge V V' u) M))
    (hG : V3Main.T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => KG2 V a Lv cv u) M)) :
    V3Main.T2AtV3 (fun M _ => T2VRAK V3Main.SeedPF.KAG2P M) := by
  intro M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV
  obtain ⟨_, _, hV'ot, hVV⟩ :=
    V3Main.t2CopyResV3 C.std C.ne (V3Main.coreW C.S C.I) hz h2 r L hlen hr n hn σ ρP hCN hCP hGP
  have hrP : r < (G2 M r L (n - 1)).length := Nat.lt_of_le_of_lt hri hi
  have hVa : ρP.v r ≤ ρP.v i := v_le_of_le1 (vMono1_of hCP hGP) (i + 1) r i (Nat.lt_succ_self i) hg
  refine ⟨fun _ => ?_, ?_⟩
  · exact ka_of_edge (hGP.ot_v r hrP) hV'ot (hGP.ot_v i hi) huV hVa hVV
      (hE M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV)
  · exact hG M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV

#print axioms ka_of_edge
#print axioms t2VRAK_KAG2P_of_edge

end Ytosk.ACpV
