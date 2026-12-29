import Inverse.VaultReturnStrictFrame

/-! # Strict growth through a bump, adapted from Ytosk.V3T2Seed1 and Ytosk.V3RootPath -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace StrictTake
variable (ctx : Data M x) (hG : Good3 M (valuation M))
include ctx hG

/-- **The bump child `x` is lost**: `v′(i) < v(i)`. -/
theorem bump_end {i : Nat} (hi : i < x) (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i ≠ 0)
    {L : List Nat} (hch : children M i = L ++ [x]) (hxb : col M x = bump M i) :
    (valuation (M.take x)).v i < (valuation M).v i := by
  have hx := ctx.len
  have st := Sibling.take (i:=x) ctx.std
  obtain ⟨rk,hrk⟩ := rk_std st.1 st.2
  have mono := (Truncation.erase ctx.std hx hG ctx.pre.ot_o).2
  have hlenT : (M.take x).length = x := by rw [List.length_take]; omega
  have hiT : i < (M.take x).length := by omega
  have hiM : i < M.length := by omega
  have hoff := chg_off hx (consistent ctx.std.1 ctx.std.2) hG (consistent st.1 st.2) hrk
  have hxM : x ∈ children M i := by rw [hch]; simp
  have hpx : par M 0 x = some i := (mem_children_iff.mp hxM).2
  -- the row-1 parent does not change
  have hV : vOpt (valuation (M.take x)) (par (M.take x) 1 i) = vOpt (valuation M) (par M 1 i) := by
    rw [par_take M 1 i hi]
    cases hp : par M 1 i with
    | none => rfl
    | some m =>
      show (valuation (M.take x)).v m = (valuation M).v m
      have hm := par_lt M 1 i m hp
      apply (hoff m (by omega)).2
      intro hCm
      exact (chg_struct hx ctx.inv.r0p ctx.inv.z2 ctx.inv.sibDec ctx.inv.z1c ctx.inv.uat ctx.inv.uab hCm).1 rfl (by omega) |>.2.2 i hi hp
  have hVot : isOT (vOpt (valuation M) (par M 1 i)) = true := by
    cases hp : par M 1 i with
    | none => rfl
    | some m => exact hG.ot_v m (by have := par_lt M 1 i m hp; omega)
  -- the children of `i` in `M.take x`
  have hLx : ∀ d ∈ L, d < x := (sib_order (children_sorted M i) (R := []) (by rw [hch])).1
  have hchT : children (M.take x) i = L := by
    rw [children_take, hch, List.filter_append, List.filter_eq_self.mpr
      (fun d hd => by simp only [decide_eq_true_eq]; exact hLx d hd)]
    simp
  -- the earlier bump terms do not grow
  have hbtL : ∀ d ∈ L, bumpTerm (M.take x) (valuation (M.take x)) i d ≤ bumpTerm M (valuation M) i d := by
    intro d hd
    have hdx : d < x := hLx d hd
    unfold bumpTerm
    rw [col_take M hdx, bump_take M hi]
    split
    · have hex : ∀ e ∈ children M d, e < x := by
        intro e he
        have hel := (mem_children he).2
        rcases Nat.lt_or_ge e x with h | h
        · exact h
        · exfalso
          have hex : e = x := by omega
          rw [hex] at he
          have hdi : d = i := Option.some.inj ((mem_children_iff.mp he).2.symm.trans hpx)
          have hdM : d ∈ children M i := by rw [hch]; simp [hd]
          have := (mem_children hdM).1; omega
      have hchd : children (M.take x) d = children M d := by
        rw [children_take, List.filter_eq_self]
        intro e he; simp only [decide_eq_true_eq]; exact hex e he
      rw [hchd]
      have hot' : ∀ t ∈ (children M d).map (valuation (M.take x)).o, isOT t = true := by
        intro t ht; obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht; exact (ctx.pre.ot_o e (by rw [lenT hx]; exact hex e he))
      have hot : ∀ t ∈ (children M d).map (valuation M).o, isOT t = true := by
        intro t ht; obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht; exact hG.ot_o e (mem_children he).2
      exact omega_le_omega (isOT_sumN _ hot') (isOT_sumN _ hot)
        (sumN_le2 (forall2_map_le (fun e he => (mono e (hex e he)).1)) hot' hot)
    · exact le_refl _
  set Pl := one :: L.map (bumpTerm M (valuation M) i) with hPl
  set Pl' := one :: L.map (bumpTerm (M.take x) (valuation (M.take x)) i) with hPl'
  have hPlot : ∀ t ∈ Pl, isOT t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht; exact isOT_bumpTerm hG i d
  have hPlot' : ∀ t ∈ Pl', isOT t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
      exact isOT_bumpTerm_of (fun e he => by
        rw [List.length_take] at he; exact (ctx.pre.ot_o e (by rw [lenT hx]; omega))) i d
  have hbtx : bumpTerm M (valuation M) i x = one := by
    unfold bumpTerm; rw [if_pos hxb, children_last_nil hx]; simp [omega_z]
  have hvM : (valuation M).v i = sf (add (vOpt (valuation M) (par M 1 i)) (omega (sumN (Pl ++ [one])))) := by
    rw [((consistent ctx.std.1 ctx.std.2) i hiM).2]; unfold vRhs
    rw [if_neg h1, if_neg h2, hch, List.map_append, List.map_singleton, hbtx, ← List.cons_append]
  have hvT : (valuation (M.take x)).v i = sf (add (vOpt (valuation M) (par M 1 i)) (omega (sumN Pl'))) := by
    rw [((consistent st.1 st.2) i hiT).2]; unfold vRhs
    rw [entry_take M 1 hi, entry_take M 2 hi, if_neg h1, if_neg h2, hV, hchT]
  have hP'ot : isOT (sumN Pl') = true := isOT_sumN _ hPlot'
  have hPot : isOT (sumN (Pl ++ [one])) = true := isOT_sumN _ (fun t ht => by
    rcases List.mem_append.mp ht with h | h
    · exact hPlot t h
    · simp at h; rw [h]; rfl)
  have hle : sumN Pl' ≤ sumN Pl :=
    sumN_le2 (List.Forall₂.cons (le_refl _) (forall2_map_le hbtL)) hPlot' hPlot
  have hP : sumN Pl' < sumN (Pl ++ [one]) := sumN_lt_snoc hPlot rfl hle (T.z_lt_psi _ _ _)
  rw [hvM, hvT, sf_ot (isOT_add hVot (isOT_omega hP'ot)), sf_ot (isOT_add hVot (isOT_omega hPot))]
  exact add_lt_add_left _ (omega_lt_omega hP'ot hPot hP)

/-- **`v_strict_bump` with trailing non-bump children** after `j`. -/
theorem bump_inner {i j k : Nat} (hi : i < x) (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i ≠ 0)
    {L K R : List Nat} (hch : children M i = L ++ [j] ++ R) (hjb : col M j = bump M i)
    (hR : ∀ e ∈ R, col M e ≠ bump M i)
    (hchj : children M j = K ++ [k]) (hLx : ∀ d ∈ L, ∀ e ∈ children M d, e < x)
    (hIH : k < x → (valuation (M.take x)).o k < (valuation M).o k) : (valuation (M.take x)).v i < (valuation M).v i := by
  have hx := ctx.len
  have st := Sibling.take (i:=x) ctx.std
  obtain ⟨rk,hrk⟩ := rk_std st.1 st.2
  have mono := (Truncation.erase ctx.std hx hG ctx.pre.ot_o).2
  have hlenT : (M.take x).length = x := by rw [List.length_take]; omega
  have hiT : i < (M.take x).length := by omega
  have hiM : i < M.length := by omega
  have hoff := chg_off hx (consistent ctx.std.1 ctx.std.2) hG (consistent st.1 st.2) hrk
  have hjM : j ∈ children M i := by rw [hch]; simp
  have hkM : k ∈ children M j := by rw [hchj]; simp
  have hij := (mem_children hjM).1
  have hjk := (mem_children hkM).1
  have hkl := (mem_children hkM).2
  have hjx : j < x := by omega
  have hV : vOpt (valuation (M.take x)) (par (M.take x) 1 i) = vOpt (valuation M) (par M 1 i) := by
    rw [par_take M 1 i hi]
    cases hp : par M 1 i with
    | none => rfl
    | some m =>
      show (valuation (M.take x)).v m = (valuation M).v m
      have hm := par_lt M 1 i m hp
      apply (hoff m (by omega)).2
      intro hCm
      exact (chg_struct hx ctx.inv.r0p ctx.inv.z2 ctx.inv.sibDec ctx.inv.z1c ctx.inv.uat ctx.inv.uab hCm).1 rfl (by omega) |>.2.2 i hi hp
  have hVot : isOT (vOpt (valuation M) (par M 1 i)) = true := by
    cases hp : par M 1 i with
    | none => rfl
    | some m => exact hG.ot_v m (by have := par_lt M 1 i m hp; omega)
  have hLj : ∀ d ∈ L, d < j := (sib_order (children_sorted M i) (R := R) (by rw [hch]; simp)).1
  have hchT : children (M.take x) i = L ++ [j] ++ R.filter (fun d => decide (d < x)) := by
    rw [children_take, hch, List.filter_append, List.filter_append]
    congr 2
    · rw [List.filter_eq_self]
      intro d hd; have := hLj d hd; simp only [decide_eq_true_eq]; omega
    · simp [hjx]
  have hbtL : ∀ d ∈ L, bumpTerm (M.take x) (valuation (M.take x)) i d = bumpTerm M (valuation M) i d := by
    intro d hd
    have hdx : d < x := by have := hLj d hd; omega
    have hdM : d ∈ children M i := by rw [hch]; simp [hd]
    have hjT : j ∈ children (M.take x) i := by rw [hchT]; simp
    unfold bumpTerm
    rw [col_take M hdx, bump_take M hi]
    split
    · have hchd : children (M.take x) d = children M d := by
        rw [children_take, List.filter_eq_self]
        intro e he; simp only [decide_eq_true_eq]; exact hLx d hd e he
      rw [hchd]
      congr 2
      apply List.map_congr_left
      intro e he
      have hex := hLx d hd e he
      apply (hoff e hex).1
      intro hCe
      exact chg_only_last hx ctx.inv.r0p ctx.inv.z2 ctx.inv.sibDec ctx.inv.z1c ctx.inv.uat ctx.inv.uab h2 hdM hjT (hLj d hd) hCe
        (Anc0.step (mem_children_iff.mp he).2 (Anc0.refl d))
    · rfl
  have hbtR : ∀ t ∈ R.map (bumpTerm M (valuation M) i), t = z := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    unfold bumpTerm; rw [if_neg (hR e he)]
  have hbtR' : ∀ t ∈ (R.filter (fun d => decide (d < x))).map (bumpTerm (M.take x) (valuation (M.take x)) i), t = z := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    rw [List.mem_filter] at he
    have hex : e < x := by simpa using he.2
    unfold bumpTerm; rw [col_take M hex, bump_take M hi, if_neg (hR e he.1)]
  -- the bump term of `j` drops strictly (as in `v_strict_bump`)
  set G := sumN (K.map (valuation M).o ++ [(valuation M).o k]) with hGdef
  have hKk : ∀ d ∈ K, d < k := (sib_order (children_sorted M j) (R := []) (by rw [hchj])).1
  have hKx : ∀ d ∈ K, d < x := fun d hd => by have := hKk d hd; omega
  have hKot : ∀ t ∈ K.map (valuation M).o, isOT t = true := by
    intro t ht; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht; exact hG.ot_o d (by have := hKx d hd; omega)
  have hKot' : ∀ t ∈ K.map (valuation (M.take x)).o, isOT t = true := by
    intro t ht; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht; exact (ctx.pre.ot_o d (by rw [lenT hx]; exact hKx d hd))
  have hKle : sumN (K.map (valuation (M.take x)).o) ≤ sumN (K.map (valuation M).o) :=
    sumN_le2 (forall2_map_le (fun d hd => (mono d (hKx d hd)).1)) hKot' hKot
  have hkot : isOT ((valuation M).o k) = true := hG.ot_o k hkl
  have hGot : isOT G = true := isOT_sumN _ (fun t ht => by
    rcases List.mem_append.mp ht with h | h
    · exact hKot t h
    · simp at h; rw [h]; exact hkot)
  obtain ⟨G', hG'ot, hG'lt, hbtj⟩ : ∃ G', isOT G' = true ∧ G' < G ∧
      bumpTerm (M.take x) (valuation (M.take x)) i j = omega G' := by
    have hbt : bumpTerm (M.take x) (valuation (M.take x)) i j = omega (sumN ((children (M.take x) j).map (valuation (M.take x)).o)) := by
      unfold bumpTerm; rw [col_take M hjx, bump_take M hi, if_pos hjb]
    rw [hbt]
    by_cases hkx : k < x
    · have hchjT : children (M.take x) j = K ++ [k] := by
        rw [children_take, hchj, List.filter_eq_self]
        intro d hd
        rcases List.mem_append.mp hd with h | h
        · simp only [decide_eq_true_eq]; exact hKx d h
        · simp at h; subst h; simp only [decide_eq_true_eq]; exact hkx
      have hk' : isOT ((valuation (M.take x)).o k) = true := (ctx.pre.ot_o k (by rw [lenT hx]; exact hkx))
      refine ⟨_, ?_, ?_, rfl⟩
      · rw [hchjT, List.map_append, List.map_singleton]
        exact isOT_sumN _ (fun t ht => by
          rcases List.mem_append.mp ht with h | h
          · exact hKot' t h
          · simp at h; rw [h]; exact hk')
      · rw [hchjT, List.map_append, List.map_singleton]
        exact sumN_snoc_lt hKot' hKot hk' hkot hKle (hIH hkx)
    · have hkx' : k = x := by omega
      have hchjT : children (M.take x) j = K := by
        rw [children_take, hchj, List.filter_append, List.filter_eq_self.mpr
          (fun d hd => by simp only [decide_eq_true_eq]; exact hKx d hd)]
        simp [hkx']
      refine ⟨_, ?_, ?_, rfl⟩
      · rw [hchjT]; exact isOT_sumN _ hKot'
      · rw [hchjT]
        exact sumN_lt_snoc hKot hkot hKle (by
          obtain ⟨s0, y0, h0⟩ := o_psi_form (consistent ctx.std.1 ctx.std.2) hkl; rw [h0]; exact T.z_lt_psi _ _ _)
  -- assemble
  set Pl := one :: L.map (bumpTerm M (valuation M) i) with hPl
  have hPlot : ∀ t ∈ Pl, isOT t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht; exact isOT_bumpTerm hG i d
  have hbtjM : bumpTerm M (valuation M) i j = omega G := by
    unfold bumpTerm; rw [if_pos hjb, hchj, List.map_append, List.map_singleton]
  have hPGot : ∀ t ∈ Pl ++ [omega G], isOT t = true := fun t ht => by
    rcases List.mem_append.mp ht with h | h
    · exact hPlot t h
    · simp at h; rw [h]; exact isOT_omega hGot
  have hPG'ot : ∀ t ∈ Pl ++ [omega G'], isOT t = true := fun t ht => by
    rcases List.mem_append.mp ht with h | h
    · exact hPlot t h
    · simp at h; rw [h]; exact isOT_omega hG'ot
  have hvM : (valuation M).v i = sf (add (vOpt (valuation M) (par M 1 i)) (omega (sumN (Pl ++ [omega G])))) := by
    rw [((consistent ctx.std.1 ctx.std.2) i hiM).2]; unfold vRhs
    rw [if_neg h1, if_neg h2, hch, List.map_append, List.map_append, List.map_singleton, hbtjM,
      ← List.cons_append, ← List.cons_append, sumN_append_zs hPGot _ hbtR]
  have hvT : (valuation (M.take x)).v i = sf (add (vOpt (valuation M) (par M 1 i)) (omega (sumN (Pl ++ [omega G'])))) := by
    rw [((consistent st.1 st.2) i hiT).2]; unfold vRhs
    rw [entry_take M 1 hi, entry_take M 2 hi, if_neg h1, if_neg h2, hV, hchT, List.map_append, List.map_append,
      List.map_singleton, hbtj, List.map_congr_left hbtL, ← List.cons_append, ← List.cons_append,
      sumN_append_zs hPG'ot _ hbtR']
  have hP'ot : isOT (sumN (Pl ++ [omega G'])) = true := isOT_sumN _ hPG'ot
  have hPot : isOT (sumN (Pl ++ [omega G])) = true := isOT_sumN _ hPGot
  have hP : sumN (Pl ++ [omega G']) < sumN (Pl ++ [omega G]) :=
    sumN_snoc_lt hPlot hPlot (isOT_omega hG'ot) (isOT_omega hGot) (le_refl _)
      (omega_lt_omega hG'ot hGot hG'lt)
  rw [hvM, hvT, sf_ot (isOT_add hVot (isOT_omega hP'ot)), sf_ot (isOT_add hVot (isOT_omega hPot))]
  exact add_lt_add_left _ (omega_lt_omega hP'ot hPot hP)
end StrictTake

#print axioms StrictTake.bump_end
#print axioms StrictTake.bump_inner
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
