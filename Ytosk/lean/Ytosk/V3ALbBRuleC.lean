/-
**lb-t2-bump, case C1: the rule of the last counted child from two statements about terms (2026-11-15, LbB).**

`C1RuleC` (V3ALbBFlow) is a statement about one `o` frame of `M` and of `T = M.take x`. Here the matrix part is
proved, and two statements about terms are left:

- `TermTCo`  : `V < v`: `fsD(ψ_v(step(v, pre, a)), k) < sh^k(ψ_v(step(v, pre, a₂)))`,
- `TermTCarg`: `fsD(step(V, pre, a), k) < sh^k(step(V, pre, a₂))`,

for standard terms with `V < V′`, `a = ψ_s(y)`, `a₂ = ψ_{s₂}(y₂)`, `V < s₂`, `a₂ ≤ a` and
`fsD(a, k) < sh^k(a₂)` (`sh = sh V V′`). Brute force: agents/…/lb-t2-bump/bump-c/c1-rules/test_rules.py.

Matrix part:
- `sib_before_unchanged` : if `j` is a child of `w` that is counted in `T`, no call below an earlier child `d` of
  `w` changes. (A change below `d` enters through an upgrade into the next column after the subtree of `d`
  (`ICC`); that column is a child of `w`, an upgrade target and topped in `T` (`TopC`), so it is not `j`, and the
  argument repeats.)
- the frame of `w` is the same in `M` and `T` (`cl_eq_take_of`), `v(w)` and the earlier counted children keep
  their values (`chg_off`), the chain child satisfies `o_T(j) ≤ o_M(j)` (`PO.le`).
- `c1RuleC_of_terms` : `TermTCo` and `TermTCarg` give `C1RuleC`.
-/
import Ytosk.V3ALbBForm

namespace Ytosk.ALbB
open T Classical Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfAbsW Ytosk.WfT2X Ytosk.G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The rule of the last counted child off `r`, as a statement about terms. -/
def TermTCo : Prop :=
  ∀ (V V' v pre s y s2 y2 : T) (k : Nat),
    isOT V = true → isOT V' = true → V < V' → V < v → V < s2 → isOT pre = true →
    isOT (psi s y z) = true → isOT (psi s2 y2 z) = true → psi s2 y2 z ≤ psi s y z →
    isOT (psi v (step v pre s y z) z) = true → isOT (psi v (step v pre s2 y2 z) z) = true →
    fsD (psi s y z) (natT k) < shIt V V' (psi s2 y2 z) k →
    fsD (psi v (step v pre s y z) z) (natT k) < shIt V V' (psi v (step v pre s2 y2 z) z) k

/-- The rule of the last counted child at `r`, as a statement about terms. -/
def TermTCarg : Prop :=
  ∀ (V V' pre s y s2 y2 : T) (k : Nat),
    isOT V = true → isOT V' = true → V < V' → V < s2 → isOT pre = true →
    isOT (psi s y z) = true → isOT (psi s2 y2 z) = true → psi s2 y2 z ≤ psi s y z →
    isOT (psi V (step V pre s y z) z) = true → isOT (psi V (step V pre s2 y2 z) z) = true →
    fsD (psi s y z) (natT k) < shIt V V' (psi s2 y2 z) k →
    fsD (step V pre s y z) (natT k) < shIt V V' (step V pre s2 y2 z) k

/-- `natT k < Ω_a` for `a ≠ 0`. -/
theorem natT_lt_om {a : T} (ha : a ≠ z) (k : Nat) : natT k < psi a z z := by
  cases k with
  | zero => exact T.z_lt_psi _ _ _
  | succ k =>
    show psi z z (natT k) < psi a z z
    rw [T.psi_lt_psi]; exact Or.inl (LB.pos_of_ne_z ha)

/-- The iterates of the shift on `Ω_t`, `V < t`. -/
theorem shIt_om {V V' t : T} (hV : isOT V = true) (hV' : isOT V' = true) (hVV : V < V')
    (ht : isOT t = true) (hVt : V < t) :
    ∀ k, isOT (tqN V V' t k) = true ∧ V < tqN V V' t k ∧
      shIt V V' (psi t z z) k = psi (tqN V V' t k) z z
  | 0 => ⟨ht, hVt, rfl⟩
  | k + 1 => by
    obtain ⟨hot, hlt, he⟩ := shIt_om hV hV' hVV ht hVt k
    refine ⟨isOT_shf hV hV' hVV hot, lt_trans hVV (lt_shf hV hV' (le_of_lt hVV) hot hlt), ?_⟩
    show sh V V' (shIt V V' (psi t z z) k) = psi (shf V V' (tqN V V' t k)) z z
    rw [he, sh_psi_gt hlt, sh_z]

section
variable {M : Mat} {x : Nat} (hx : x + 1 = M.length)
  (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
include hx hR0 hZ2 hSD hZ1 hUAT hUAB

/-- **No change below an earlier sibling of a child counted in the prefix.** -/
theorem sib_before_unchanged {w j : Nat} (hj : j ∈ children M w) (hjx : j < x)
    (hcj : Counted (M.take x) w j) :
    ∀ n d, j - d ≤ n → d ∈ children M w → d < j → ∀ b d', ChgX M x b d' → Anc0 M d d' → False := by
  have hpj : par M 0 j = some w := (mem_children_iff.mp hj).2
  intro n
  induction n with
  | zero => intro d hn hd hdj; omega
  | succ n ih =>
    intro d hn hd hdj b d' hchg hAd
    have hwd := (mem_children hd).1
    have hpd : par M 0 d = some w := (mem_children_iff.mp hd).2
    have hnA : ¬ Anc0 M d (x - 1) := by
      intro hA
      have hAj : Anc0 M d j := anc_between hA j (by omega) (by omega)
      have := (anc0_par hAj (by omega) hpj).le
      omega
    obtain ⟨c', hNext, hc'x, hu, hchg'⟩ :=
      (chg_struct hx hR0 hZ2 hSD hZ1 hUAT hUAB hchg).2 d (by omega) hAd hnA
    obtain ⟨hdc', hall, hnot⟩ := hNext
    have hc'j : c' ≤ j := by
      by_contra h
      have hAj : Anc0 M d j := hall j (by omega) (by omega)
      have := (anc0_par hAj (by omega) hpj).le
      omega
    have hAwc : Anc0 M w c' := anc_between (anc0_of_child hj) c' (by omega) hc'j
    obtain ⟨p', hp'⟩ := par0_of_anc hAwc (by omega)
    have hAwp : Anc0 M w p' := anc0_par hAwc (by omega) hp'
    have hp'c := par_lt M 0 c' p' hp'
    have hp'w : p' = w := by
      by_contra hne
      have hwp : w < p' := lt_of_le_of_ne hAwp.le (Ne.symm hne)
      rcases Nat.lt_or_ge p' d with h | h
      · have hAp'd : Anc0 M p' d := anc_between (Anc0.step hp' (Anc0.refl p')) d (by omega) (by omega)
        have := (anc0_par hAp'd (by omega) hpd).le
        omega
      · exact hnot (Anc0.step hp' (hall p' h hp'c))
    rw [hp'w] at hp'
    have hc'M : c' ∈ children M w := mem_children_iff.mpr ⟨by omega, hp'⟩
    have hTop := (chg_struct hx hR0 hZ2 hSD hZ1 hUAT hUAB hchg').1 rfl hc'x
    have hiu : isUpg (M.take x) c' = true := by
      unfold isUpg
      rw [List.any_eq_true]
      refine ⟨c' - 1, List.mem_range.mpr (by rw [List.length_take]; omega), ?_⟩
      rw [upg_take M (by omega)]
      exact decide_eq_true hu
    have hncnt : ¬ Counted (M.take x) w c' := fun h => h.2 ⟨hiu, hTop.1⟩
    have hc'ne : c' ≠ j := fun e => hncnt (e ▸ hcj)
    exact ih c' (by omega) hc'M (by omega) false c' hchg' (Anc0.refl c')

end

/-- **`C1RuleC` from the two statements about terms.** -/
theorem c1RuleC_of_terms (hTo : TermTCo) (hTa : TermTCarg) : C1RuleC := by
  intro M ρ rk Ctx hz h2 r L q hlen hr hq hqr hncl hun τ hτ k w j hwx hj hjx hcj hlater hjH hjP
  have hM := Ctx.std
  have hS := Ctx.ne
  have I : Inv3W M ρ rk := coreW Ctx.S Ctx.I
  have hx : r + L + 1 = M.length := hlen
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hrM : r < M.length := by omega
  have hx1 : M.length - 1 = r + L := by omega
  have hτ' : Cons (M.take (M.length - 1)) τ := by rw [hx1]; exact hτ
  have hG := good3_take_anyV3U I (Ctx.drop (by omega)) (by omega) hτ'
  rw [hx1] at hG
  have hRk : Rk (M.take (r + L)) rk := rk_take_all I.rank I.r0p I.z2 I.sd I.z1 I.uab (r + L) (by omega)
  have hvr : τ.v r = ρ.v r := v_take_of_untopped I hlen (by omega) (topP_C hM hS I hlen hr hq hqr) hτ
  have hux : ∀ c, upg M (r + L - 1) = some c → c = r + L := by
    intro c hc; rw [hun] at hc; cases hc
  obtain ⟨hpq, hnqT, hxb⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrq : r < q := par_lt M 0 _ _ hpq
  have he2r : entry M 2 r = 0 := (par2_facts I.z2 (by omega) hr).1
  have hxq : r + L ∈ children M q := mem_children_iff.mpr ⟨by omega, hq⟩
  have hqM : q ∈ children M r := mem_children_iff.mpr ⟨by omega, hpq⟩
  -- the row-1 entry of `q` is that of `x`, above that of `r`
  have he1q : entry M 1 r < entry M 1 q := by
    have h1 := par1_entry_lt (par1_x_r (by omega) I.z2 I.z1 hr)
    have : entry M 1 (r + L) = entry M 1 q := by
      have : entry M 1 (r + L) = (col M (r + L)).2.1 := rfl; rw [this, hxb]; rfl
    omega
  have hqH : HighD M r q := by
    refine ⟨anc0_of_par M 0 r q hpq, by omega, fun q' hrq' hq'q hq'r => ?_⟩
    by_cases hq' : q' = q
    · rw [hq']; exact he1q
    · exfalso
      have := anc0_of_par_ne hq'q hq' hpq
      exact hq'r (anc0_antisymm this hrq')
  have he2q : entry M 2 q ≠ 0 := by have := I.be q (r + L) hxq hxb; omega
  have hchg : ChgX M (r + L) false q := ChgX.snb (by omega) he2q hxq hxb
  have hTop := (chg_struct hx I.r0p I.z2 I.sd I.z1 I.uat I.uab hchg).1 rfl hqx
  -- the drop relation
  obtain ⟨hC0, hR0, hG0, hdrop⟩ := t2_drop_ctxV3 I (Ctx.drop (by omega)) hlen
  have hagT := cons_unique hτ hC0 hRk
  have hwj : w < j := (mem_children hj).1
  have hpj : par M 0 j = some w := (mem_children_iff.mp hj).2
  have hwN : w < (M.take (r + L)).length := by rw [List.length_take]; omega
  have hjN' : j < (M.take (r + L)).length := by rw [List.length_take]; omega
  have hjN : j ∈ children (M.take (r + L)) w := by
    rw [children_take]; exact List.mem_filter.mpr ⟨hj, by simpa using hjx⟩
  -- `w ≠ q`
  have hwq : w ≠ q := by
    intro e
    rw [e] at hjN hcj
    exact hTop.2.1 j hjN hcj
  have hjq : j ≠ q := by
    intro e
    rw [e, hpq] at hpj
    have hwr : w = r := (Option.some.inj hpj).symm
    rw [e, hwr] at hcj
    exact hnqT hcj
  have hkids : ∀ c ∈ children M w, c < r + L := fun c hc => child_lt_xG hx hq hwq hc
  -- `q` is not counted at `r` in `M`
  have hnqM : ¬ Counted M r q := by
    intro hcM
    apply hnqT
    refine ⟨by rw [col_take M hqx, bump_take M hrx]; exact hcM.1, ?_⟩
    rintro ⟨hu, _⟩
    apply hcM.2
    refine ⟨?_, ?_⟩
    · have h := isUpg_take_r (M := M) (r := r + L - 1) (by omega) (c := q)
        (by rw [show r + L - 1 + 1 = r + L by omega]; exact hu)
      exact h
    · have hsplit := split_last_max _ (r + L) (children_sorted M q) hxq
        (fun d hd => by have := (mem_children hd).2; omega)
      unfold topped
      rw [hsplit, List.getLast?_append, List.getLast?_singleton]
      simp only [Option.some_or]
      exact decide_eq_true hxb
  -- the counted children of a column other than `q` are the same in `M` and `T`
  have hCLeq : ∀ u, u < r + L → u ≠ q → CL M u = CL (M.take (r + L)) u := by
    intro u hux' huq
    have hchu : children (M.take (r + L)) u = children M u := by
      rw [children_take, List.filter_eq_self]
      intro c hc
      simpa using child_lt_xG hx hq huq hc
    unfold CL
    rw [hchu]
    apply List.filter_congr
    intro c hc
    have hcx : c < r + L := child_lt_xG hx hq huq hc
    by_cases hcq : c = q
    · have hur : u = r := by
        have h1 := (mem_children_iff.mp hc).2
        rw [hcq, hpq] at h1
        exact (Option.some.inj h1).symm
      rw [hcq, hur]
      simp [hnqM, hnqT]
    · have h := cnt_eqNG hx hq hux hux' hcx hcq
      simp [h]
  -- the frame of `w` in `T`
  obtain ⟨Lc, hCL⟩ : ∃ Lc, CL (M.take (r + L)) w = Lc ++ [j] := by
    unfold CL
    apply filter_last (children_sorted _ w) hjN (by simpa using hcj)
    intro j' hj' hjj'
    rw [children_take] at hj'
    obtain ⟨hj'M, hj'x⟩ := List.mem_filter.mp hj'
    simpa using hlater j' hj'M hjj' (by simpa using hj'x)
  have hCLM : CL M w = Lc ++ [j] := by rw [hCLeq w hwx hwq, hCL]
  -- `v(w)` and the earlier counted children are unchanged
  have hoff := chg_off hx I.cons I.good hτ hRk
  have hvw : τ.v w = ρ.v w := by
    apply (hoff w hwx).2
    intro h
    exact ((chg_struct hx I.r0p I.z2 I.sd I.z1 I.uat I.uab h).1 rfl hwx).2.1 j hjN hcj
  have hLcM : ∀ d ∈ Lc, d ∈ children M w ∧ d < j := by
    intro d hd
    have hdcl : d ∈ CL (M.take (r + L)) w := by rw [hCL]; simp [hd]
    have hdT := cl_mem_children hdcl
    rw [children_take] at hdT
    refine ⟨(List.mem_filter.mp hdT).1, ?_⟩
    have hsorted : (CL (M.take (r + L)) w).Pairwise (· < ·) := by
      unfold CL; exact List.Pairwise.filter _ (children_sorted _ w)
    rw [hCL] at hsorted
    exact (List.pairwise_append.mp hsorted).2.2 d hd j (by simp)
  have hLc : ∀ d ∈ Lc, τ.o d = ρ.o d := by
    intro d hd
    obtain ⟨hdM, hdj⟩ := hLcM d hd
    apply (hoff d (by omega)).1
    intro h
    exact sib_before_unchanged hx I.r0p I.z2 I.sd I.z1 I.uat I.uab hj hjx hcj (j - d) d (le_refl _) hdM
      hdj true d h (Anc0.refl d)
  -- the values of the chain child
  have hjM : j < M.length := by omega
  have hwM : w < M.length := by omega
  have hojT : τ.o j = psi (τ.v j) (argT (M.take (r + L)) τ j) z := o_cl_eq hτ hG hjN'
  have hojM : ρ.o j = psi (ρ.v j) (argT M ρ j) z := o_cl_eq I.cons I.good hjM
  have hVj : ρ.v r < τ.v j := (high_v I.e00 I.r01 (by omega) hτ hG hRk hvr j hjx hjH).1
  have hle : τ.o j ≤ ρ.o j := by
    rw [(hagT j hjN').1]; exact (hdrop j hjx).1.le
  have hVot : isOT (ρ.v r) = true := I.good.ot_v r hrM
  have hs'ot : isOT (qnS M ρ r L q) = true := qnS_ot I hrM L q
  have hVs' : ρ.v r < qnS M ρ r L q := qnS_gt M ρ r L q
  have hprem : fsD (ρ.o j) (natT k) < shIt (ρ.v r) (qnS M ρ r L q) (τ.o j) k := by
    rcases hjP with ⟨_, hSV, hCLj⟩ | ⟨_, hSA⟩
    · have hoT : τ.o j = psi (τ.v j) z z := by rw [hojT]; unfold argT; rw [hCLj]; rfl
      have hoM : ρ.o j = psi (ρ.v j) z z := by
        rw [hojM]; unfold argT; rw [hCLeq j hjx hjq, hCLj]; rfl
      have hvjz : ρ.v j ≠ z := by
        intro h0
        have hl := (hdrop j hjx).1.le
        rw [← (hagT j hjN').1, hoT, hoM, h0] at hl
        rcases LB.psi_z_le_iff.mp hl with h | ⟨h, _⟩
        · exact T.not_lt_z _ h
        · rw [h] at hVj; exact T.not_lt_z _ hVj
      obtain ⟨_, _, he⟩ := shIt_om hVot hs'ot hVs' (hG.ot_v j hjN') hVj k
      rw [hoM, hoT, he]
      unfold SVk at hSV
      by_cases hsj : isSucc (ρ.v j) = true
      · rw [fsD_leaf hsj hvjz]
        refine natT_lt_om ?_ k
        intro h0
        rw [h0] at hSV
        exact T.not_lt_z _ hSV
      · have hsj' : isSucc (ρ.v j) = false := by simpa using hsj
        rw [fsD_sub hvjz hsj']
        exact psi_lt_psi_z_iff.mpr (Or.inl hSV)
    · unfold SAk at hSA
      rw [if_neg (fun e => hjH.2.1 e.symm)] at hSA
      exact hSA
  -- the two frames
  obtain ⟨hsingT, hdecT⟩ := cl_vals hτ hG hwN
  rw [hCL, List.map_append, List.map_singleton, hojT] at hsingT hdecT
  obtain ⟨hsingM, hdecM⟩ := cl_vals I.cons I.good hwM
  rw [hCLM, List.map_append, List.map_singleton, hojM] at hsingM hdecM
  have hargT : argT (M.take (r + L)) τ w =
      step (τ.v w) (spArg (τ.v w) z (sumN (Lc.map τ.o))) (τ.v j) (argT (M.take (r + L)) τ j) z := by
    show spArg (τ.v w) z (sumN ((CL (M.take (r + L)) w).map τ.o)) = _
    rw [hCL, List.map_append, List.map_singleton, hojT, spArg_snoc hsingT hdecT]
  have hargM : argT M ρ w =
      step (ρ.v w) (spArg (ρ.v w) z (sumN (Lc.map ρ.o))) (ρ.v j) (argT M ρ j) z := by
    show spArg (ρ.v w) z (sumN ((CL M w).map ρ.o)) = _
    rw [hCLM, List.map_append, List.map_singleton, hojM, spArg_snoc hsingM hdecM]
  have hpre : spArg (τ.v w) z (sumN (Lc.map τ.o)) = spArg (ρ.v w) z (sumN (Lc.map ρ.o)) := by
    rw [hvw, List.map_congr_left hLc]
  rw [hpre, hvw] at hargT
  have hLot : ∀ t ∈ Lc.map ρ.o, isOT t = true := fun t ht => (hsingM t (List.mem_append_left _ ht)).1
  have hpreot : isOT (spArg (ρ.v w) z (sumN (Lc.map ρ.o))) = true :=
    isOT_spArg _ _ _ rfl (isOT_sumN _ hLot)
  have hoTw : τ.o w = psi (ρ.v w) (argT (M.take (r + L)) τ w) z := by
    have h : τ.o w = psi (τ.v w) (argT (M.take (r + L)) τ w) z := o_cl_eq hτ hG hwN
    rw [h, hvw]
  have hoMw : ρ.o w = psi (ρ.v w) (argT M ρ w) z := o_cl_eq I.cons I.good hwM
  have hotM : isOT (psi (ρ.v w) (argT M ρ w) z) = true := by rw [← hoMw]; exact I.good.ot_o w hwM
  have hotT : isOT (psi (ρ.v w) (argT (M.take (r + L)) τ w) z) = true := by
    rw [← hoTw]; exact hG.ot_o w hwN
  have haM : isOT (psi (ρ.v j) (argT M ρ j) z) = true := by rw [← hojM]; exact I.good.ot_o j hjM
  have haT : isOT (psi (τ.v j) (argT (M.take (r + L)) τ j) z) = true := by
    rw [← hojT]; exact hG.ot_o j hjN'
  rw [hojM, hojT] at hprem hle
  rw [hargM] at hotM
  rw [hargT] at hotT
  unfold SAk
  by_cases hwr : w = r
  · rw [if_pos hwr]
    rw [hwr] at hargM hargT hotM hotT
    rw [hargM, hargT]
    exact hTa _ _ _ _ _ _ _ k hVot hs'ot hVs' hVj (by rw [hwr] at hpreot; exact hpreot) haM haT hle hotM hotT hprem
  · rw [if_neg hwr, hoMw, hoTw, hargM, hargT]
    have hAw : Anc0 M r w := anc0_par hjH.1 hjH.2.1 hpj
    have hwH : HighD M r w := highD_of_anc hjH hAw (anc0_of_child hj) hwr
    have hVw : ρ.v r < ρ.v w := by
      rw [← hvw]; exact (high_v I.e00 I.r01 (by omega) hτ hG hRk hvr w hwx hwH).1
    exact hTo _ _ _ _ _ _ _ _ k hVot hs'ot hVs' hVw hVj hpreot haM haT hle hotM hotT hprem

end Ytosk.ALbB

#print axioms Ytosk.ALbB.sib_before_unchanged
#print axioms Ytosk.ALbB.c1RuleC_of_terms
