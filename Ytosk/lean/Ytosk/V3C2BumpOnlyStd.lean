import Ytosk.V3C2Take

/-!
**`BumpOnly` holds on every standard matrix** (2026-12-11).

`BumpOnly M`: if `b` is a bump child of `w` (`col b = bump w`) and a child `c` of `b` has `e1(w) ≤ e1(c)`, then
`children(w) = [b]`.

- `BumpLeaf` (a field of `SInvX`): `b` is the last child of `w`.
- Suppose a child `a` of `w` comes just before `b`. Every child of `w` is a bump child (`all_bump_of_last`), so
  `col a = col b`.
- The first child `b + 1` of `b` has `e1(b + 1) ≥ e1(c) ≥ e1(w)` (`SibDec` on the children of `b`).
- `S1` (`S1_std`: consecutive sibling subtrees do not increase): `subT(b) ≤ subT(a)`. With `col a = col b`, the
  subtree of `a` has a second column `a + 1` (a child of `a`) with `col(b + 1) ≤ col(a + 1)`, hence
  `e1(a + 1) ≥ e1(b + 1) ≥ e1(w)`.
- `BumpLeaf` for `w, a, a + 1`: `a` is the last child of `w`, a contradiction with `a < b`.
-/

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G V3Main V3Main.SeedPF AQS

/-- The second column of a subtree is the next column, and it is a child. -/
theorem subT_second {M : Mat} {a : Nat} {t : Nat × Nat × Nat} {T' : Mat}
    (h : subT M a = col M a :: t :: T') :
    a + 1 < M.length ∧ t = col M (a + 1) ∧ entry M 0 a < entry M 0 (a + 1) := by
  unfold subT at h
  have h' := (List.cons.inj h).2
  by_cases hl : a + 1 < M.length
  · rw [List.drop_eq_getElem_cons hl, ← col_getElem' hl, List.takeWhile_cons] at h'
    by_cases hp : entry M 0 a < entry M 0 (a + 1)
    · have hd : decide (entry M 0 a < (col M (a + 1)).1) = true := by
        change decide (entry M 0 a < entry M 0 (a + 1)) = true
        simp [hp]
      simp only [hd, ↓reduceIte] at h'
      exact ⟨hl, (List.cons.inj h').1.symm, hp⟩
    · have hd : decide (entry M 0 a < (col M (a + 1)).1) = false := by
        change decide (entry M 0 a < entry M 0 (a + 1)) = false
        simp [hp]
      simp only [hd] at h'
      simp at h'
  · rw [List.drop_eq_nil_of_le (by omega)] at h'
    simp at h'

/-- The subtree of a column with a child starts with the column and the next column. -/
theorem subT_of_child {M : Mat} {b : Nat} (hR0 : R0P M) (hb1 : b + 1 ∈ children M b) :
    ∃ B, subT M b = col M b :: col M (b + 1) :: B := by
  have hlt : b + 1 < M.length := (mem_children hb1).2
  have he0 : entry M 0 (b + 1) = entry M 0 b + 1 := hR0 _ _ (mem_children_iff.mp hb1).2
  unfold subT
  rw [List.drop_eq_getElem_cons hlt, ← col_getElem' hlt, List.takeWhile_cons]
  have hp : decide (entry M 0 b < (col M (b + 1)).1) = true := by
    change decide (entry M 0 b < entry M 0 (b + 1)) = true
    simp [he0]
  simp only [hp, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- **`BumpOnly` on every standard matrix other than `SRO`** (from `S1_std`, `BumpLeaf`, `SibDec`, `Z1C`, `BumpE2`). -/
theorem bumpOnly_std {M : Mat} (hM : Std M) (hS : M ≠ SRO) : BumpOnly M := by
  obtain ⟨X, _⟩ := sInvXJ_std hM hS
  have hR0 := X.r0p
  have hZ2 := X.z2
  obtain ⟨hSD, hZ1, hBE, hBL⟩ := X.loc
  intro w b c hb hbcol hc hle
  obtain ⟨_, _, _, hlastw⟩ := hBL w b c hb hbcol hc hle
  obtain ⟨_, hbmax⟩ := getLast_children hlastw
  obtain ⟨l, hl⟩ : ∃ l, children M w = l ++ [b] := List.getLast?_eq_some_iff.mp hlastw
  rcases List.eq_nil_or_concat l with h0 | ⟨l', a, hla⟩
  · rw [hl, h0]; rfl
  exfalso
  rw [List.concat_eq_append] at hla
  have hsplit : children M w = l' ++ a :: b :: [] := by rw [hl, hla]; simp
  have ha : a ∈ children M w := by rw [hsplit]; simp
  have hab : a < b := by
    have hs := children_sorted M w
    rw [hsplit] at hs
    have h2 := (List.pairwise_append.mp hs).2.1
    simp at h2
    exact h2
  have hcola : col M a = bump M w := Ytosk.AQS.all_bump_of_last hR0 hZ2 hSD hZ1 hBE hb hbcol hbmax a ha
  -- the first child of `b` reaches the row 1 of `w`
  have hb1 : b + 1 ∈ children M b := first_child hc
  have hcb1 : b + 1 ≤ c := (mem_children hc).1
  have hcol1 : colLe (col M c) (col M (b + 1)) := sib_colLe hSD hb1 hc hcb1
  have h0b1 := hR0 (b + 1) b (mem_children_iff.mp hb1).2
  have h0c := hR0 c b (mem_children_iff.mp hc).2
  have he1b1 : entry M 1 w ≤ entry M 1 (b + 1) := by
    unfold colLe at hcol1
    rw [entry_col M c, entry_col M (b + 1)] at hcol1
    simp only at hcol1
    omega
  -- `S1` on the consecutive siblings `a`, `b`
  have hseq := S1_std hM w l' [] a b hsplit
  obtain ⟨B, hsubb⟩ := subT_of_child hR0 hb1
  have hab_col : col M a = col M b := hcola.trans hbcol.symm
  have hsuba : ∃ t T', subT M a = col M a :: t :: T' := by
    rcases hA : (M.drop (a + 1)).takeWhile (fun q => decide (entry M 0 a < q.1)) with _ | ⟨t, T'⟩
    · exfalso
      have hsa : subT M a = [col M a] := by unfold subT; rw [hA]
      rw [hsa, hsubb] at hseq
      have := (seqLtB_cons_false hseq).2 hab_col
      rw [seqLtB_nil_cons] at this
      cases this
    · exact ⟨t, T', by unfold subT; rw [hA]⟩
  obtain ⟨t, T', hsa⟩ := hsuba
  obtain ⟨ha1L, ht, he0a1⟩ := subT_second hsa
  rw [hsa, hsubb] at hseq
  have htail := (seqLtB_cons_false hseq).2 hab_col
  have hcmp := colLtB_false (seqLtB_cons_false htail).1
  rw [ht] at hcmp
  have hpa1 : par M 0 (a + 1) = some a := par0_next he0a1
  have ha1 : a + 1 ∈ children M a := mem_children_iff.mpr ⟨ha1L, hpa1⟩
  have h0a1 := hR0 (a + 1) a hpa1
  have h0a := hR0 a w (mem_children_iff.mp ha).2
  have h0b := hR0 b w (mem_children_iff.mp hb).2
  have he1a1 : entry M 1 w ≤ entry M 1 (a + 1) := by
    rw [entry_col M (b + 1), entry_col M (a + 1)] at hcmp
    simp only at hcmp
    omega
  obtain ⟨_, _, _, hlast2⟩ := hBL w a (a + 1) ha hcola ha1 he1a1
  rw [hlastw] at hlast2
  have := Option.some.inj hlast2
  omega

/-- The hypothesis `hBO` of `res65`/`res75` holds. -/
theorem hBO_holds : T2AtV3 (fun M _ => BumpOnly M) :=
  fun _ _ _ C _ _ => bumpOnly_std C.std C.ne

end Ytosk.AC2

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
    (hC2PathR14 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR14 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hP : T2AtV3 (fun M _ => ACpF.C1UntopPath M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR14 hInL hP hLev hLast2 hCopy hKG3

theorem translation_order_res66
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res65 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 AC2.hBO_holds hC2PathR14
    hInL hP hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res76
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res75 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 AC2.hBO_holds hC2PathR14
    hInL hP hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.AC2.bumpOnly_std
#print axioms Ytosk.AC2.hBO_holds
#print axioms Ytosk.V3Main.SeedPF.translation_order_res66
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res76
