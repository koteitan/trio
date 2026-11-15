/-
**lb-t2-bump: the shapes of the calls that depend on `o(r)`, `r` not the last column (2026-11-15, agent LbB).**

In class bump the chain of the lower bound is the set of calls before `r` that depend on `o(r)` (`DepX M r`),
and `r = P_2(x)` is not the last column of `M`. The shape lemmas `hOS_t1X`, `dv_shapeX` (V3T2D) are stated for the
last column. Here they are transported from the prefix `M′ = M.take (r + 1)`, whose last column is `r`.

Facts used about `M` and `M′` at the columns `≤ r`: the children of a column before `r` are the same (they are
`≤ r`), columns, bump columns, row-1 parents and upgrades of columns before `r` are the same. `isUpg` can differ
(a column `≥ r` of `M` may upgrade to an ancestor before `r`), but only in one direction: `isUpg M′ c → isUpg M c`.
So a counted child in `M` is counted in `M′` (`counted_take`), `DepX M r ⊆ DepX M′ r` at the columns `≤ r`
(`dep_take`), and the shape in `M′` gives the shape in `M` by inverting the derivation of `DepX M r`
(`oShapeD_of_take`, `vShape_of_take`).

- `oShapeD_r` : `OShapeD M r i` for `i < r` with `DepX M r true i`.
- `vShape_r`  : `VShape M r i` for `i < r` with `DepX M r false i`.
- `fsD_natT_le` : `fsD(t, k) ≤ t` for every term `t` (used at a call that does not depend on `o(r)`).
-/
import Ytosk.V3ALbBBase
import Ytosk.V3ALbEVal

namespace Ytosk.ALbB
open T Classical Ytosk Ytosk.LB Ytosk.WfQrL1 Ytosk.WfQrL2 Ytosk.WfQrL3 Ytosk.WfQrL4 Ytosk.WfQrL10
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The last column upgrades to nothing. -/
theorem upg_last_none {N : Mat} {k : Nat} (h : k + 1 = N.length) : upg N k = none := by
  unfold upg
  rw [if_pos (Or.inr (Or.inr h))]

/-- A column with row 2 zero is not an upgrade target. -/
theorem isUpg_e2z {N : Mat} {d : Nat} (h : entry N 2 d = 0) : isUpg N d = false := by
  cases hu : isUpg N d with
  | false => rfl
  | true => exact absurd rfl (ne_of_e2z h d (Or.inr hu))

section
variable {M : Mat} {r : Nat} (hrM : r + 1 < M.length) (he2r : entry M 2 r = 0)
  (hch : ∀ i c, i < r → c ∈ children M i → c ≤ r)
include hrM he2r hch

omit he2r in
theorem children_take_r {i : Nat} (hi : i < r) : children (M.take (r + 1)) i = children M i := by
  rw [children_take, List.filter_eq_self]
  intro c hc
  have := hch i c hi hc
  simp only [decide_eq_true_eq]; omega

omit he2r in
theorem topped_take_r {c : Nat} (hc : c < r) : topped (M.take (r + 1)) c = topped M c :=
  topped_eq_of (children_take_r hrM hch hc)
    (fun d hd => col_take M (by have := hch c d hc hd; omega)) (bump_take M (by omega))

omit he2r hch in
theorem isUpg_take_r {c : Nat} (h : isUpg (M.take (r + 1)) c = true) : isUpg M c = true := by
  unfold isUpg at h ⊢
  rw [List.any_eq_true] at h ⊢
  obtain ⟨k, hk, hu⟩ := h
  have hu' : upg (M.take (r + 1)) k = some c := of_decide_eq_true hu
  have hkl := List.mem_range.mp hk
  rw [List.length_take] at hkl
  have hkr : k < r := by
    by_contra hge
    have hk1 : k + 1 = (M.take (r + 1)).length := by rw [List.length_take]; omega
    rw [upg_last_none hk1] at hu'; cases hu'
  refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
  rw [upg_take M (by omega)] at hu'
  exact decide_eq_true hu'

/-- **A child counted in `M` is counted in the prefix** `M.take (r + 1)` (columns before `r`). -/
theorem counted_take {i c : Nat} (hi : i < r) (hc : c ∈ children M i) (h : Counted M i c) :
    Counted (M.take (r + 1)) i c := by
  have hcr := hch i c hi hc
  refine ⟨by rw [col_take M (by omega), bump_take M (by omega)]; exact h.1, ?_⟩
  rintro ⟨hu, ht⟩
  rcases Nat.lt_or_ge c r with hlt | hge
  · exact h.2 ⟨isUpg_take_r hrM hu, by rw [← topped_take_r hrM hch hlt]; exact ht⟩
  · have hce : c = r := by omega
    rw [hce, isUpg_e2z (by rw [entry_take M 2 (by omega)]; exact he2r)] at hu
    cases hu

/-- **An uncounted child in the prefix is uncounted in `M`.** -/
theorem uncounted_of_take {i d : Nat} (hi : i < r) (hd : d ∈ children M i)
    (h : col (M.take (r + 1)) d = bump (M.take (r + 1)) i ∨
      (isUpg (M.take (r + 1)) d = true ∧ topped (M.take (r + 1)) d = true)) :
    col M d = bump M i ∨ (isUpg M d = true ∧ topped M d = true) := by
  by_contra hn
  have hcn : Counted M i d := ⟨fun hb => hn (Or.inl hb), fun hu => hn (Or.inr hu)⟩
  have hc' := counted_take hrM he2r hch hi hd hcn
  rcases h with h | h
  · exact hc'.1 h
  · exact hc'.2 h

/-- **`DepX M r ⊆ DepX (M.take (r + 1)) r`** at the columns `≤ r`. -/
theorem dep_take {rk : Bool → Nat → Nat} (hRM : Rk M rk) :
    ∀ {b : Bool} {i : Nat}, DepX M r b i → i ≤ r → DepX (M.take (r + 1)) r b i := by
  intro b i h
  induction h with
  | leaf => intro _; exact DepX.leaf
  | @ochild i c hc hcb hcu hd ih =>
    intro hi
    rcases Nat.lt_or_ge i r with hir | hir
    · have hcr := hch i c hir hc
      have hcn := counted_take hrM he2r hch hir hc ⟨hcb, hcu⟩
      exact DepX.ochild (by rw [children_take_r hrM hch hir]; exact hc) hcn.1 hcn.2 (ih hcr)
    · have : i = r := by omega
      rw [this]; exact DepX.leaf
  | @ov i hd ih => intro hi; exact DepX.ov (ih hi)
  | @vpar i m h1 hp hd ih =>
    intro hi
    have hmi := par_lt M 1 i m hp
    exact DepX.vpar (by rw [entry_take M 1 (by omega)]; exact h1)
      (by rw [par_take M 1 i (by omega)]; exact hp) (ih (by omega))
  | @vupg i k h1 h2 hu hd ih =>
    intro hi
    rcases Nat.lt_or_ge i r with hir | hir
    · have hk := upg_le hu
      exact DepX.vupg (by rw [entry_take M 1 (by omega)]; exact h1)
        (by rw [entry_take M 2 (by omega)]; exact h2)
        (by rw [upg_take M (by omega)]; exact hu) (ih (by omega))
    · exfalso
      have hie : i = r := by omega
      have hd' : DepX M r false i := DepX.vupg h1 h2 hu hd
      rw [hie] at hd'
      have h1' := (WfQnL4.depX_rk hRM (show r < M.length by omega) hd').2
      have h2' := (hRM r (by omega)).1
      omega
  | @vbump i j k h1 h2 hj hjb hk hd ih =>
    intro hi
    rcases Nat.lt_or_ge i r with hir | hir
    · have hjr := hch i j hir hj
      have hjne : j ≠ r := by
        intro e
        have := e2_of_col (show col M j = (entry M 0 i + 1, entry M 1 i, 1) from hjb)
        rw [e] at this; omega
      have hjr' : j < r := by omega
      have hkr := hch j k hjr' hk
      exact DepX.vbump (by rw [entry_take M 1 (by omega)]; exact h1)
        (by rw [entry_take M 2 (by omega)]; exact h2)
        (by rw [children_take_r hrM hch hir]; exact hj)
        (by rw [col_take M (by omega), bump_take M (by omega)]; exact hjb)
        (by rw [children_take_r hrM hch hjr']; exact hk) (ih hkr)
    · exfalso
      have hie : i = r := by omega
      rw [hie] at h2; exact h2 he2r

/-- **The `o` shape in `M` from the `o` shape in the prefix.** -/
theorem oShapeD_of_take {rk : Bool → Nat → Nat} (hRM : Rk M rk) {i : Nat} (hi : i < r)
    (hD : DepX M r true i) (h : OShapeD (M.take (r + 1)) r i) : OShapeD M r i := by
  have hchi := children_take_r hrM hch hi
  rcases h with ⟨hv', hnc'⟩ | ⟨hv', L, c, R, hch', hcb', hcu', hR', hL', hcd'⟩
  · -- every child is uncounted
    have hnc : ∀ d ∈ children M i, col M d = bump M i ∨ (isUpg M d = true ∧ topped M d = true) :=
      fun d hd => uncounted_of_take hrM he2r hch hi hd (hnc' d (by rw [hchi]; exact hd))
    refine Or.inl ⟨?_, hnc⟩
    cases hD with
    | leaf => exact absurd hi (Nat.lt_irrefl _)
    | @ochild _ c0 hc0 hcb0 hcu0 hdc =>
      exfalso
      rcases hnc c0 hc0 with h | h
      · exact hcb0 h
      · exact hcu0 h
    | ov hv => exact hv
  · -- the last counted child
    have hnv : ¬ DepX M r false i := fun hv => hv' (dep_take hrM he2r hch hRM hv (le_of_lt hi))
    rw [hchi] at hch'
    have hRu : ∀ d ∈ R, col M d = bump M i ∨ (isUpg M d = true ∧ topped M d = true) :=
      fun d hd => uncounted_of_take hrM he2r hch hi (by rw [hch']; simp [hd]) (hR' d hd)
    have hLn : ∀ d ∈ L, Counted M i d → ¬ DepX M r true d := by
      intro d hd hcn hdd
      have hdM : d ∈ children M i := by rw [hch']; simp [hd]
      exact hL' d hd (counted_take hrM he2r hch hi hdM hcn)
        (dep_take hrM he2r hch hRM hdd (hch i d hi hdM))
    cases hD with
    | leaf => exact absurd hi (Nat.lt_irrefl _)
    | ov hv => exact absurd hv hnv
    | @ochild _ c0 hc0 hcb0 hcu0 hdc =>
      have hc0' := hc0
      rw [hch'] at hc0'
      have hc0e : c0 = c := by
        rcases List.mem_append.mp hc0' with hl | hl
        · exact absurd hdc (hLn c0 hl ⟨hcb0, hcu0⟩)
        · rcases List.mem_cons.mp hl with he | hr'
          · exact he
          · exfalso
            rcases hRu c0 hr' with h | h
            · exact hcb0 h
            · exact hcu0 h
      rw [hc0e] at hcb0 hcu0 hdc
      exact Or.inr ⟨hnv, L, c, R, hch', hcb0, hcu0, hRu, hLn, hdc⟩

/-- **The `v` shape in `M` from the `v` shape in the prefix.** -/
theorem vShape_of_take {rk : Bool → Nat → Nat} (hRM : Rk M rk) {i : Nat} (hi : i < r)
    (hD : DepX M r false i) (h : VShape (M.take (r + 1)) r i) : VShape M r i := by
  have hchi := children_take_r hrM hch hi
  obtain ⟨h1', hpd', hcase⟩ := h
  have hpd : ∀ m, par M 1 i = some m → ¬ DepX M r false m := by
    intro m hm hdm
    have hmi := par_lt M 1 i m hm
    exact hpd' m (by rw [par_take M 1 i (by omega)]; exact hm)
      (dep_take hrM he2r hch hRM hdm (by omega))
  refine ⟨by rw [entry_take M 1 (by omega)] at h1'; exact h1', hpd, ?_⟩
  rcases hcase with ⟨h2', hu', hk', hkd'⟩ | ⟨h2', L, K, j, k, hch', hjb', hchj', hkd', hK', hL'⟩
  · -- upgrade frame
    rw [entry_take M 2 (by omega)] at h2'
    rw [upg_take M (by omega)] at hu'
    refine Or.inl ⟨h2', hu', hk', ?_⟩
    cases hD with
    | vpar h1 hp hdm => exact absurd hdm (hpd _ hp)
    | vupg h1 h2 hu hdk =>
      rw [hu'] at hu
      cases hu
      exact hdk
    | vbump h1 h2 hj0 hjb0 hk0 hdk0 => exact absurd h2' h2
  · -- bump frame
    rw [entry_take M 2 (by omega)] at h2'
    rw [hchi] at hch'
    have hjM : j ∈ children M i := by rw [hch']; simp
    have hjr := hch i j hi hjM
    rw [col_take M (by omega), bump_take M (by omega)] at hjb'
    have hjne : j ≠ r := by
      intro e
      have := e2_of_col (show col M j = (entry M 0 i + 1, entry M 1 i, 1) from hjb')
      rw [e] at this; omega
    have hjr' : j < r := by omega
    rw [children_take_r hrM hch hjr'] at hchj'
    have hKn : ∀ d ∈ K, ¬ DepX M r true d := by
      intro d hd hdd
      have hdM : d ∈ children M j := by rw [hchj']; simp [hd]
      exact hK' d hd (dep_take hrM he2r hch hRM hdd (hch j d hjr' hdM))
    have hsorted := children_sorted M i
    rw [hch'] at hsorted
    have hLlt : ∀ d ∈ L, d < r := by
      intro d hd
      have := (List.pairwise_append.mp hsorted).2.2 d hd j (by simp)
      omega
    have hLn : ∀ d ∈ L, ∀ e ∈ children M d, e < r ∧ ¬ DepX M r true e := by
      intro d hd e he
      have hdr := hLlt d hd
      obtain ⟨her, hnd⟩ := hL' d hd e (by rw [children_take_r hrM hch hdr]; exact he)
      exact ⟨her, fun hde => hnd (dep_take hrM he2r hch hRM hde (le_of_lt her))⟩
    refine Or.inr ⟨h2', L, K, j, k, hch', hjb', hchj', ?_, hKn, hLn⟩
    cases hD with
    | vpar h1 hp hdm => exact absurd hdm (hpd _ hp)
    | vupg h1 h2 hu hdk => exact absurd h2 h2'
    | @vbump _ j0 k0 h1 h2 hj0 hjb0 hk0 hdk0 =>
      have hj0' := hj0
      rw [hch'] at hj0'
      rcases List.mem_append.mp hj0' with hl | hl
      · exact absurd hdk0 (hLn j0 hl k0 hk0).2
      · have hj0e : j0 = j := by simpa using hl
        rw [hj0e, hchj'] at hk0
        rcases List.mem_append.mp hk0 with hl' | hl'
        · exact absurd hdk0 (hKn k0 hl')
        · have hk0e : k0 = k := by simpa using hl'
          rw [hk0e] at hdk0; exact hdk0

/-- **The `o` shape of a call before `r` that depends on `o(r)`.** The structural facts are those of the prefix
`M.take (r + 1)`; `g` is the row-0 parent of `r`. -/
theorem oShapeD_r {rk : Bool → Nat → Nat} (hRM : Rk M rk)
    (hR0 : R0P (M.take (r + 1))) (hZ2 : Z2 (M.take (r + 1))) (hSD : SibDec (M.take (r + 1)))
    (hZ1 : Z1C (M.take (r + 1))) (hUAT : UAT (M.take (r + 1))) (hUAB : UAB (M.take (r + 1)))
    {g : Nat} (hg : par M 0 r = some g) {i : Nat} (hi : i < r) (hD : DepX M r true i) :
    OShapeD M r i := by
  have hx' : r + 1 = (M.take (r + 1)).length := by rw [List.length_take]; omega
  have hXu' : ∀ i, upg (M.take (r + 1)) i ≠ some r := by
    intro i h
    have := upg_target_e2 h
    rw [entry_take M 2 (by omega)] at this; omega
  have hXb' : ∀ p, par (M.take (r + 1)) 0 r = some p → col (M.take (r + 1)) r ≠ bump (M.take (r + 1)) p := by
    intro p _ h
    have := e2_of_col (show col (M.take (r + 1)) r =
      (entry (M.take (r + 1)) 0 p + 1, entry (M.take (r + 1)) 1 p, 1) from h)
    rw [entry_take M 2 (by omega)] at this; omega
  have hg' : par (M.take (r + 1)) 0 r = some g := by rw [par_take M 0 r (by omega)]; exact hg
  have hD' := dep_take hrM he2r hch hRM hD (le_of_lt hi)
  exact oShapeD_of_take hrM he2r hch hRM hi hD
    (oShapeD_of_oShape hi hD' (hOS_t1X hx' hR0 hZ2 hSD hZ1 hUAT hUAB hXu' hXb' hg' i hi hD'))

/-- **The `v` shape of a call before `r` that depends on `o(r)`.** -/
theorem vShape_r {rk : Bool → Nat → Nat} (hRM : Rk M rk)
    (hR0 : R0P (M.take (r + 1))) (hZ2 : Z2 (M.take (r + 1))) (hSD : SibDec (M.take (r + 1)))
    (hZ1 : Z1C (M.take (r + 1))) (hUAT : UAT (M.take (r + 1))) (hUAB : UAB (M.take (r + 1)))
    {g : Nat} (hg : par M 0 r = some g) {i : Nat} (hi : i < r) (hD : DepX M r false i) :
    VShape M r i := by
  have hx' : r + 1 = (M.take (r + 1)).length := by rw [List.length_take]; omega
  have hXu' : ∀ i, upg (M.take (r + 1)) i ≠ some r := by
    intro i h
    have := upg_target_e2 h
    rw [entry_take M 2 (by omega)] at this; omega
  have hXb' : ∀ p, par (M.take (r + 1)) 0 r = some p → col (M.take (r + 1)) r ≠ bump (M.take (r + 1)) p := by
    intro p _ h
    have := e2_of_col (show col (M.take (r + 1)) r =
      (entry (M.take (r + 1)) 0 p + 1, entry (M.take (r + 1)) 1 p, 1) from h)
    rw [entry_take M 2 (by omega)] at this; omega
  have hg' : par (M.take (r + 1)) 0 r = some g := by rw [par_take M 0 r (by omega)]; exact hg
  have hD' := dep_take hrM he2r hch hRM hD (le_of_lt hi)
  exact vShape_of_take hrM he2r hch hRM hi hD
    (dv_shapeX hx' hR0 hZ2 hSD hZ1 hUAT hUAB hXu' hXb' hg' hi hD')

end

/-! ## `fsD(t, k) ≤ t` -/

theorem natT_le_om {a : T} (ha : a ≠ z) (k : Nat) : natT k ≤ psi a z z := by
  cases k with
  | zero => exact z_le _
  | succ k =>
    show psi z z (natT k) ≤ psi a z z
    exact psi_le_psi_of (Or.inl (pos_of_ne_z ha))

/-- **`fsD(t, k) ≤ t`** for every term. -/
theorem fsD_natT_le (k : Nat) : ∀ t : T, fsD t (natT k) ≤ t
  | z => by simp [fsD]
  | psi a b (psi c d e) => by
    have ih := fsD_natT_le k (psi c d e)
    show psi a b (fsD (psi c d e) (natT k)) ≤ psi a b (psi c d e)
    exact psi_le_psi_of (Or.inr ⟨rfl, Or.inr ⟨rfl, ih⟩⟩)
  | psi a b z => by
    by_cases hb : b = z
    · subst hb
      by_cases ha : a = z
      · subst ha
        have : fsD (psi z z z) (natT k) = z := by simp [fsD]
        rw [this]; exact z_le _
      · by_cases hs : isSucc a = true
        · rw [fsD_leaf hs ha]; exact natT_le_om ha k
        · have hs' : isSucc a = false := by simpa using hs
          rw [fsD_sub ha hs']
          have ih := fsD_natT_le k a
          rcases (le_iff _ _).mp ih with h | h
          · exact psi_le_psi_of (Or.inl h)
          · rw [h]
    · by_cases hs : isSucc b = true
      · have hbe := init_app_one hs
        rw [← hbe, WfCofC1.fsD_succArg]
        cases k with
        | zero => exact z_le _
        | succ k => exact le_of_lt (mulT_succ_lt a (init b) k)
      · have hs' : isSucc b = false := by simpa using hs
        rw [fsD_psi hb hs']
        have ih := fsD_natT_le k b
        rcases (le_iff _ _).mp ih with h | h
        · exact psi_le_psi_of (Or.inr ⟨rfl, Or.inl h⟩)
        · rw [h]

end Ytosk.ALbB

#print axioms Ytosk.ALbB.oShapeD_r
#print axioms Ytosk.ALbB.vShape_r
#print axioms Ytosk.ALbB.fsD_natT_le
