/-
**Step monotonicity of `v` at `t = 2`, exported from the engine (agent Sib, 2026-11-15).**

The engine of `t = 2` proves `σ.v i ≤ ρ.v i` for every `i < x` on the way to the comparison of the roots
(`hoff`: equal off the dependency set; `hdl`: `σ < ρ` on it) and keeps only the roots.  This file repeats
`t2_assembleRootXU`, `t2_sv_rootXU`, `t2_qr_rootXU`, `t2_qn_rootXU` (`WfT2R4U.lean`) and `t2_rootV3U`
(`V3T2RootV3U.lean`) with the conclusion `∀ i < x, σ.v i ≤ ρ.v i`; the proofs are the same up to the last step.
-/
import Ytosk.V3T2RootV3U
import Ytosk.V3ASibLocal

namespace Ytosk.ASib
open T Classical Ytosk.WfAbsW Ytosk.WfT2X WfExQ1 WfExQ2 WfT2X WfAbsW
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

theorem t2_assembleMonoXU {M N : Mat} {S W : Bool → Nat → Prop} {Bd : Nat → Prop} {bnd p : Nat} {ρ σ : Valn}
    {rkM rkN : Bool → Nat → Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
    (hCN : Cons N σ) (hRN : Rk N rkN)
    (hF : FrameClosed M ρ) (hFO : FrameOT M ρ) (hVS : VSmallF M ρ) (hTD : BumpTermDec M ρ)
    (hKD : BumpKidsDec M ρ)
    (hlenM : bnd + 1 = M.length) (hbN : bnd ≤ N.length)
    -- structural agreement before `bnd`
    (hchA : ∀ i, i < bnd → children N i = children M i)
    (hpS : S true p ∨ W true p) (hp2 : entry M 2 p = 0 ∨ S false p)
    (hpb : ∀ i, p ∈ children M i → col M p ≠ bump M i)
    (he : ∀ y i, i < bnd → entry N y i = entry M y i)
    (hpar1 : ∀ i, i < bnd → par N 1 i = par M 1 i)
    (hupg : ∀ i, i < bnd → ¬ S false i → upg N i = upg M i)
    (hcnt : ∀ i c, i < bnd → ¬ S true i → c ∈ children M i → c < bnd → (Counted N i c ↔ Counted M i c))
    (hxSW : ∀ i c, i < bnd → c ∈ children M i → bnd ≤ c → S true i ∨ W true i)
    (hupS : ∀ i k, i < bnd → upg M i = some k → bnd ≤ k → S false i)
    (hbjN : ∀ i j, i < bnd → j ∈ children N i → bnd ≤ j → col N j ≠ bump N i)
    (hbjS : ∀ i j, i < bnd → j ∈ children M i → bnd ≤ j → col M j = bump M i → S false i)
    (hbkS : ∀ i j k, i < bnd → j ∈ children M i → j < bnd → col M j = bump M i → k ∈ children M j →
      bnd ≤ k → S false i)
    -- the shape of `D` in `M`
    (hWD : ∀ i, W true i → DepS M S true i)
    (hWv : ∀ i, ¬ W false i)
    (hWo : ∀ i c, c ∈ children M i → Counted M i c → W true c → S true i)
    (hWb : ∀ i j c, entry M 1 i ≠ 0 → entry M 2 i ≠ 0 → j ∈ children M i → col M j = bump M i →
      c ∈ children M j → W true c → S false i)
    (hDvNil : ∀ c, c < bnd → ¬ W true c → ¬ S true c → DepS M S false c → CL M c = [])
    (hDvNilS : ∀ c, c < bnd → ¬ W true c → S true c → DepS M S false c → CL N c = [])
    (hCLnil : ∀ c, c < bnd → ¬ W true c → CL M c = [] → CL N c = [])
    (hOS : ∀ i, i < bnd → ¬ S true i → ¬ W true i → DepS M S true i → ¬ DepS M S false i →
      ∃ L c R, children M i = L ++ c :: R ∧ Counted M i c ∧ DepS M S true c ∧
        (∀ d ∈ R, ¬ Counted M i d) ∧ (∀ d ∈ L, Counted M i d → ¬ DepS M S true d))
    (hVSh : ∀ i, i < bnd → ¬ S false i → DepS M S false i →
      (∀ m, par M 1 i = some m → ¬ DepS M S false m) ∧
      (entry M 2 i ≠ 0 → ∃ Lb Kb j k, children M i = Lb ++ [j] ∧ col M j = bump M i ∧
        children M j = Kb ++ [k] ∧ (∀ d ∈ Kb, ¬ DepS M S true d) ∧
        (∀ d ∈ Lb, ∀ e ∈ children M d, ¬ DepS M S true e)))
    -- values
    (hAbsX : ∀ i, i < bnd → entry M 1 i ≠ 0 → entry M 2 i ≠ 0 → AbsAt M N ρ σ i ∨ Bd i)
    (hBdUp : ∀ i k, upg M i = some k → Bd k → Bd i)
    (hBdF : ∀ i c, Bd c → c ∈ CL M i → CL M c = [] ∧ CL N c = [] ∧
      (par M 1 c = some i ∨ ∀ u, ∀ g ∈ comps u (vOpt ρ (par M 1 c)), g < σ.o c))
    (hBdK : ∀ i m p, Bd i → par M 0 i = some m → par M 0 m = some p → col M m ≠ bump M p)
    (hSeed : ∀ b i, S b i → i < bnd → DepS M S b i →
      (∀ i, i < bnd → (¬ DepS M S true i → σ.o i = ρ.o i) ∧ (¬ DepS M S false i → σ.v i = ρ.v i)) →
      (∀ b' i', rkM b' i' < rkM b i → DepS M S b' i' → i' < bnd → ¬ W b' i' → PX M Bd ρ σ b' i') →
      Lhd z (valB σ b i) (valB ρ b i) ∧ isOT (valB σ b i) = true)
    {sd : Nat} (hHA : T2HardA M N bnd sd ρ σ) (hSp : ∀ i, S true i → i = sd)
    (hOTout : ∀ b j, bnd ≤ j → j < N.length → isOT (valB σ b j) = true)
    (hWot : (∀ i, i < bnd → (¬ DepS M S true i → σ.o i = ρ.o i) ∧ (¬ DepS M S false i → σ.v i = ρ.v i)) →
      ∀ i, i < bnd → W true i → isOT (σ.o i) = true)
    (hSdec : (∀ i, i < bnd → (¬ DepS M S true i → σ.o i = ρ.o i) ∧ (¬ DepS M S false i → σ.v i = ρ.v i)) →
      ∀ i, i < bnd → (S true i ∨ W true i) → (cvals N σ i).Pairwise (fun a b => b ≤ a))
    (hGN : Good3 N σ) (hR01 : R01 M) (hR12 : R12 M) (h00 : entry M 0 0 = 0)
    (hposN : ∀ j, bnd ≤ j → j < N.length → entry N 0 j ≠ 0) (hposM : entry M 0 bnd ≠ 0)
    (hRD : ∀ R, R < bnd → Anc0 M R bnd → col M R = (0, 0, 0) → DepS M S true R ∧ ¬ W true R)
    (hWle : ∀ i, i < bnd → W true i → σ.o i ≤ ρ.o i) :
    ∀ i, i < bnd → σ.v i ≤ ρ.v i := by
  have hch : ∀ i, i < bnd → i ≠ p → children N i = children M i := fun i hi _ => hchA i hi
  have hcol : ∀ i, i < bnd → col N i = col M i := fun i hi => by
    rw [col_eq_entries, col_eq_entries, he 0 i hi, he 1 i hi, he 2 i hi]
  have hbump : ∀ i, i < bnd → bump N i = bump M i := fun i hi => by
    unfold bump; rw [he 0 i hi, he 1 i hi]
  have hoff := t2_off_gen (S := S) hC hCN hRN (by omega) hbN hch
    (by rcases hpS with h | h; exact DepS.seed h; exact hWD p h)
    (by rcases hp2 with h | h; exact Or.inl h; exact Or.inr (DepS.seed h)) hpb he hpar1
    (fun i hi hd => hupg i hi (fun hs => hd (DepS.seed hs)))
    (fun i c hi hd hc hcx => hcnt i c hi (fun hs => hd (DepS.seed hs)) hc hcx)
    (fun i c hi hc hcx => by
      rcases hxSW i c hi hc hcx with h | h
      · exact DepS.seed h
      · exact hWD i h)
    (fun i k hi hk hkx => DepS.seed (hupS i k hi hk hkx)) hbjN
    (fun i j hi hj hjx hjb => DepS.seed (hbjS i j hi hj hjx hjb))
    (fun i j k hi hj hjx hjb hk hkx => DepS.seed (hbkS i j k hi hj hjx hjb hk hkx))
  have hupgK : ∀ i k, i < bnd → upg M i = some k → ∀ j ∈ children N k, col N j = bump N k →
      ∀ k' ∈ children N j, k' < bnd → j ∈ children M k ∧ col M j = bump M k ∧ k' ∈ children M j := by
    intro i k hi hk j hj hjb k' hk' hk'b
    rcases Nat.lt_or_ge k bnd with hkb | hkb
    · have hjM : j ∈ children M k := by rw [← hchA k hkb]; exact hj
      have hjb' : j < bnd := by
        by_contra h'
        exact hbjN k j hkb hj (by omega) hjb
      refine ⟨hjM, by rw [← hcol j hjb', ← hbump k hkb]; exact hjb, ?_⟩
      rw [← hchA j hjb']; exact hk'
    · exfalso
      have := (mem_children hj).1
      have := (mem_children hk').1
      omega
  have hVc : ∀ i, i < bnd → ¬ S false i → DepS M S false i →
      entry N 1 i = entry M 1 i ∧ entry N 2 i = entry M 2 i ∧ par N 1 i = par M 1 i ∧
      (∀ m, par M 1 i = some m → ¬ DepS M S false m) ∧ upg N i = upg M i ∧
      (∀ k, upg M i = some k → DepS M S false k → k < bnd) ∧
      (entry M 2 i ≠ 0 → ∃ Lb Kb j k, children M i = Lb ++ [j] ∧ children N i = Lb ++ [j] ∧
        col M j = bump M i ∧ col N j = bump N i ∧ children M j = Kb ++ [k] ∧
        children N j = Kb ++ [k] ∧ k < bnd ∧ entry N 1 k = entry M 1 k ∧
        (∀ d ∈ Kb, ¬ DepS M S true d ∧ d < bnd) ∧
        (∀ d ∈ Lb, ∀ e ∈ children M d, ¬ DepS M S true e) ∧
        (∀ d ∈ Lb, bumpTerm N σ i d = bumpTerm M ρ i d)) := by
    intro i hi hns hD
    obtain ⟨hpnd, hbsh⟩ := hVSh i hi hns hD
    refine ⟨he 1 i hi, he 2 i hi, hpar1 i hi, hpnd, hupg i hi hns, fun k hk _ => ?_, fun h2 => ?_⟩
    · by_contra h'
      exact hns (hupS i k hi hk (by omega))
    · obtain ⟨Lb, Kb, j, k, hchi, hjb, hchj, hKnd, hLnd⟩ := hbsh h2
      have hj : j ∈ children M i := by rw [hchi]; simp
      have hjx : j < bnd := by
        by_contra h'; exact hns (hbjS i j hi hj (by omega) hjb)
      have hk : k ∈ children M j := by rw [hchj]; simp
      have hkx : k < bnd := by
        by_contra h'; exact hns (hbkS i j k hi hj hjx hjb hk (by omega))
      have hKk : ∀ d ∈ Kb, d < k := (sib_order (children_sorted M j) (R := []) (by rw [hchj])).1
      have hLj : ∀ d ∈ Lb, d < j := (sib_order (children_sorted M i) (R := []) (by rw [hchi])).1
      have hip : i ≠ p := by
        rintro rfl; rcases hp2 with h | h; exact h2 h; exact hns h
      refine ⟨Lb, Kb, j, k, hchi, by rw [hch i hi hip, hchi], hjb,
        by rw [hcol j hjx, hbump i hi]; exact hjb, hchj,
        by rw [hch j hjx (by rintro rfl; exact hpb i hj hjb), hchj], hkx, he 1 k hkx,
        fun d hd => ⟨hKnd d hd, by have := hKk d hd; omega⟩, hLnd, fun d hd => ?_⟩
      have hdj := hLj d hd
      have hdM : d ∈ children M i := by rw [hchi]; simp [hd]
      apply bumpTerm_eq_of
      · rw [hcol d (by omega), hbump i hi]
      · intro hdb
        rw [hch d (by omega) (by rintro rfl; exact hpb i hdM hdb)]
        apply List.map_congr_left
        intro e he'
        have hex : e < bnd := by
          by_contra h'; exact hns (hbkS i d e hi hdM (by omega) hdb he' (by omega))
        exact (hoff e hex).1 (hLnd d hd e he')
  have hdlR := deps_lhd_otXU (S := S) (W := W) (Bd := Bd) (bnd := bnd) hC hG hCN hRM (by omega) hbN
    hF hFO hVS hTD hKD (hHA.sv S hSp) (hHA.1.1.toS S bnd) hHA.1.2.1 hoff hOTout hWv hWo hWb (hWot hoff)
    (fun b i hs hi hd ih => hSeed b i hs hi hd hoff ih) (hHA.seed S hSp) (hHA.re S hSp) hDvNil
    (fun c hc hw hd => by
      by_cases hs : S true c
      · exact hDvNilS c hc hw hs hd
      · exact hCLnil c hc hw (hDvNil c hc hw hs hd)) hCLnil
    (by
      intro i hi hns hnw hD hv
      obtain ⟨Lp, c, R, hch', hcnt', hdc, hR, hL⟩ := hOS i hi hns hnw hD hv
      have hcM : c ∈ children M i := by rw [hch']; simp
      have hall : ∀ d ∈ children M i, d < bnd := by
        intro d hd
        by_contra h'
        rcases hxSW i d hi hd (by omega) with h | h
        · exact hns h
        · exact hnw h
      have hclM : CL M i = Lp.filter (fun d => decide (Counted M i d)) ++ [c] := by
        unfold CL
        rw [hch', List.filter_append, List.filter_cons, if_pos (by simpa using hcnt')]
        have : R.filter (fun d => decide (Counted M i d)) = [] := by
          rw [List.filter_eq_nil_iff]; intro d hd; simpa using hR d hd
        rw [this]
      have hclN : CL N i = CL M i := by
        unfold CL
        rw [hch i hi (by rintro rfl; rcases hpS with h | h; exact hns h; exact hnw h)]
        apply List.filter_congr
        intro d hd
        simp only [hcnt i d hi hns hd (hall d hd)]
      refine ⟨_, c, hclM, by rw [hclN, hclM], hdc, hall c hcM, fun d hd => ?_⟩
      have hd' := List.mem_filter.mp hd
      have hdM : d ∈ children M i := by rw [hch']; simp [hd'.1]
      exact ⟨hL d hd'.1 (by simpa using hd'.2), hall d hdM⟩)
    hVc
    hupgK hAbsX hBdUp hBdF hBdK
  have hdl : ∀ b i, DepS M S b i → i < bnd → ¬ W b i → PX M Bd ρ σ b i :=
    fun b i hD hi hW => (hdlR b i hD hi hW).1
  intro i hi
  by_cases hd : DepS M S false i
  · exact le_of_lt (hdl false i hd hi (hWv i)).lt
  · rw [(hoff i hi).2 hd]

section
variable {M : Mat} {r L d0 d1 n : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
  (hp : par M 0 (r + L) = some r) (hd0e : entry M 0 (r + L) = entry M 0 r + d0) (hn2 : 2 ≤ n)
  (hu : upg M (r + L - 1) = some (r + L))
include hlen hL hp hd0e hn2 hu

/-- **`t = 2`, `q = r`, `x − 1` upgrades to `x`: Good3 of `M[n]` before `x`.** -/
theorem t2_sv_monoXU (hBE : BumpE2 M) (hZ2 : Z2 M) (hUAT : UAT M) (hR12 : R12 M) (hR01 : R01 M)
    (h00 : entry M 0 0 = 0) (he2r : entry M 2 r = 0)
    (hrb : ∀ p, par M 0 r = some p → col M r ≠ bump M p) (hrCL : CL M r ≠ [])
    (hIUt : ∀ c, c < r + L → topped M c = true → isUpg (TRIO.gexp M r L d0 d1 n) c = isUpg M c)
    -- the shape of `D` in `M`
    (hP1 : ∀ m, par M 1 (r + L - 1) = some m → ¬ DepS M (SV r (r + L - 1)) false m)
    (hDvNil : ∀ c, c < r + L → DepS M (SV r (r + L - 1)) false c → CL M c = [])
    (hOS : ∀ i, i < r + L → ¬ SV r (r + L - 1) true i →
      DepS M (SV r (r + L - 1)) true i → ¬ DepS M (SV r (r + L - 1)) false i →
      ∃ Lp c R, children M i = Lp ++ c :: R ∧ Counted M i c ∧ DepS M (SV r (r + L - 1)) true c ∧
        (∀ d ∈ R, ¬ Counted M i d) ∧ (∀ d ∈ Lp, Counted M i d → ¬ DepS M (SV r (r + L - 1)) true d))
    (hVSh : ∀ i, i < r + L → ¬ SV r (r + L - 1) false i → DepS M (SV r (r + L - 1)) false i →
      (∀ m, par M 1 i = some m → ¬ DepS M (SV r (r + L - 1)) false m) ∧
      (entry M 2 i ≠ 0 → ∃ Lb Kb j k, children M i = Lb ++ [j] ∧ col M j = bump M i ∧
        children M j = Kb ++ [k] ∧ (∀ d ∈ Kb, ¬ DepS M (SV r (r + L - 1)) true d) ∧
        (∀ d ∈ Lb, ∀ e ∈ children M d, ¬ DepS M (SV r (r + L - 1)) true e)))
    -- values
    {ρ σ : Valn} {rkM rkN : Bool → Nat → Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
    (hCN : Cons (TRIO.gexp M r L d0 d1 n) σ) (hRN : Rk (TRIO.gexp M r L d0 d1 n) rkN)
    (hF : FrameClosed M ρ) (hFO : FrameOT M ρ) (hVS : VSmallF M ρ) (hTD : BumpTermDec M ρ)
    (hKD : BumpKidsDec M ρ)
    (hAbs : AbsWNxU M (TRIO.gexp M r L d0 d1 n) (r + L) ρ σ)
    (hNB : NotBumpKidXU M (TRIO.gexp M r L d0 d1 n) (r + L) ρ σ)
    (hHA : T2HardA M (TRIO.gexp M r L d0 d1 n) (r + L) r ρ σ)
    (hOTout : ∀ b j, r + L ≤ j → j < (TRIO.gexp M r L d0 d1 n).length → isOT (valB σ b j) = true)
    (hseed : Lhd z (σ.o r) (ρ.o r) ∧ isOT (σ.o r) = true)
    (hsdec : (cvals (TRIO.gexp M r L d0 d1 n) σ r).Pairwise (fun a b => b ≤ a))
    (hGN : Good3 (TRIO.gexp M r L d0 d1 n) σ) :
    ∀ i, i < r + L → σ.v i ≤ ρ.v i := by
  have hlN : (TRIO.gexp M r L d0 d1 n).length = r + n * L := TRIO.gexp_length hlen
  have hnL2 : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn2
  have hA : Anc0 M r (r + L) := anc0_of_par M 0 r (r + L) hp
  have hxr := col_x_ne_bump_r hp hu
  have hcolN : ∀ i, i < r + L → col (TRIO.gexp M r L d0 d1 n) i = col M i := fun i hi => col_gexp_pre hlen (by omega) hi
  have hbumpN : ∀ i, i < r + L → bump (TRIO.gexp M r L d0 d1 n) i = bump M i := fun i hi => by
    unfold bump; rw [entry_gexp_pre hlen (by omega) 0 hi, entry_gexp_pre hlen (by omega) 1 hi]
  have hchN : ∀ i, i < r + L → children (TRIO.gexp M r L d0 d1 n) i = children M i :=
    fun i hi => children_N2 hlen hL hp hd0e (by omega) hn2 hi
  have hxN2 : entry (TRIO.gexp M r L d0 d1 n) 2 (r + L) = 0 := by
    rw [(entry_xprime hlen hL hp hd0e (by omega) hn2).1, he2r]
  have hcnt : ∀ i c, i < r + L → c < r + L → (Counted (TRIO.gexp M r L d0 d1 n) i c ↔ Counted M i c) := by
    intro i c hi hc
    unfold Counted
    rw [hcolN c hc, hbumpN i hi, topped_NV hlen hL hp hd0e hn2 hxr he2r hc]
    by_cases ht : topped M c = true
    · rw [hIUt c hc ht]
    · simp [ht]
  have hxc : ∀ i c, c ∈ children M i → r + L ≤ c → c = r + L ∧ i = r := by
    intro i c hc hcx
    have := (mem_children hc).2
    have hcx' : c = r + L := by omega
    refine ⟨hcx', ?_⟩
    have h' := (mem_children_iff.mp hc).2; rw [hcx', hp] at h'; exact (Option.some.inj h').symm
  have hCLnil : ∀ c, c < r + L → ¬ (fun _ _ => False : Bool → Nat → Prop) true c → CL M c = [] →
      CL (TRIO.gexp M r L d0 d1 n) c = [] := by
    intro c hc _ hcl
    by_cases hcr : c = r
    · exact (hrCL (by rw [← hcr]; exact hcl)).elim
    · unfold CL at hcl ⊢
      rw [hchN c hc, ← hcl]
      apply List.filter_congr
      intro d hd
      have hdx : d < r + L := by
        have := (mem_children hd).2
        by_contra h'
        exact hcr (hxc c d hd (by omega)).2
      simp only [hcnt c d hc hdx]
  have hSeed : ∀ b i, SV r (r + L - 1) b i → i < r + L → DepS M (SV r (r + L - 1)) b i →
      (∀ i, i < r + L → (¬ DepS M (SV r (r + L - 1)) true i → σ.o i = ρ.o i) ∧
        (¬ DepS M (SV r (r + L - 1)) false i → σ.v i = ρ.v i)) →
      (∀ b' i', rkM b' i' < rkM b i → DepS M (SV r (r + L - 1)) b' i' → i' < r + L →
        ¬ (fun _ _ => False : Bool → Nat → Prop) b' i' →
        PX M (BdXU M (TRIO.gexp M r L d0 d1 n) ρ σ (r + L)) ρ σ b' i') →
      Lhd z (valB σ b i) (valB ρ b i) ∧ isOT (valB σ b i) = true := by
    rintro b i (⟨hb, hi'⟩ | ⟨hb, hi'⟩) _ _ hoff _
    · subst hb; rw [hi']
      exact hseed
    · subst hb; rw [hi']
      have hV : vOpt σ (par (TRIO.gexp M r L d0 d1 n) 1 (r + L - 1)) = vOpt ρ (par M 1 (r + L - 1)) := by
        rw [par_gexp_pre hlen (by omega) 1 (by omega)]
        cases hm : par M 1 (r + L - 1) with
        | none => rfl
        | some m =>
          show σ.v m = ρ.v m
          exact (hoff m (by have := par_lt M 1 _ m hm; omega)).2 (hP1 m hm)
      refine ⟨v_xm1_lhd hlen hL hn2 hu hZ2 he2r hC hG hCN hV (upgN_xm1_none hlen hL hp hd0e hn2 hu he2r), ?_⟩
      show isOT (σ.v (r + L - 1)) = true
      obtain ⟨he1, he2⟩ := upg_e12 hu
      have he2z : entry M 2 (r + L - 1) = 0 := by have := hZ2 (r + L - 1); omega
      have hVot : isOT (vOpt ρ (par M 1 (r + L - 1))) = true := by
        cases hm : par M 1 (r + L - 1) with
        | none => rfl
        | some m => exact hG.ot_v m (by have := par_lt M 1 _ m hm; omega)
      rw [(hCN (r + L - 1) (by rw [hlN]; omega)).2]
      unfold vRhs
      rw [entry_gexp_pre hlen (by omega) 1 (by omega), entry_gexp_pre hlen (by omega) 2 (by omega),
        if_neg he1, if_pos he2z, upgN_xm1_none hlen hL hp hd0e hn2 hu he2r, hV]
      show isOT (sf (add (vOpt ρ (par M 1 (r + L - 1))) one)) = true
      rw [sf_ot (isOT_add hVot rfl)]
      exact isOT_add hVot rfl
  have hRD : ∀ R, R < r + L → Anc0 M R (r + L) → col M R = (0, 0, 0) →
      DepS M (SV r (r + L - 1)) true R ∧ ¬ (fun _ _ => False : Bool → Nat → Prop) true R := by
    intro R hR hRA _
    have hRr : Anc0 M R r := anc0_par hRA (by omega) hp
    refine ⟨?_, id⟩
    apply path_upS hUAT hZ2 hR12 hBE (r - R) R r (le_refl _) (by omega) hRr (ne_of_e2z he2r)
      (DepS.seed (Or.inl ⟨rfl, rfl⟩))
    intro t _ htr
    have := htr.le
    exact ⟨r + L, by omega, hA, not_anc_out (by omega) (by omega)⟩
  exact t2_assembleMonoXU (Bd := BdXU M (TRIO.gexp M r L d0 d1 n) ρ σ (r + L)) (S := SV r (r + L - 1)) (W := fun _ _ => False) (bnd := r + L) hC hG hRM hCN hRN
    hF hFO hVS hTD hKD hlen (by rw [hlN]; omega) hchN
    (Or.inl (Or.inl ⟨rfl, rfl⟩)) (Or.inl he2r) (fun i hr hb => hrb i (mem_children_iff.mp hr).2 hb)
    (fun y i hi => entry_gexp_pre hlen (by omega) y hi) (fun i hi => par_gexp_pre hlen (by omega) 1 hi)
    (fun i hi hs => by
      rcases Nat.lt_or_ge (i + 1) (r + L) with h | h
      · rw [← upg_take _ h, gexp_take_x hlen (by omega), upg_take M h]
      · exact absurd (Or.inr ⟨rfl, by omega⟩) hs)
    (fun i c hi _ _ hcx => hcnt i c hi hcx)
    (fun i c hi hc hcx => by obtain ⟨_, rfl⟩ := hxc i c hc hcx; exact Or.inl (Or.inl ⟨rfl, rfl⟩))
    (fun i k hi hk hkx => by
      obtain ⟨_, _, _, _, hcase⟩ := upg_spec hk
      exact Or.inr ⟨rfl, by rcases hcase with h | ⟨_, h⟩ <;> omega⟩)
    (fun i j hi hj hjx hb => by
      have hjl := (mem_children hj).2
      rw [hlN] at hjl
      rcases par0_tail2 hlen hL hp hd0e (by omega) hjx hjl with ⟨hjx', _⟩ | ⟨p', hp', hp'1, _⟩
      · rw [hjx'] at hb
        have := e2_of_col (show col (TRIO.gexp M r L d0 d1 n) (r + L) = (entry (TRIO.gexp M r L d0 d1 n) 0 i + 1, entry (TRIO.gexp M r L d0 d1 n) 1 i, 1) from hb)
        omega
      · rw [(mem_children_iff.mp hj).2] at hp'; cases hp'; omega)
    (fun i j hi hj hjx hjb => by
      obtain ⟨hjx', hir⟩ := hxc i j hj hjx
      rw [hjx', hir] at hjb; exact absurd hjb hxr)
    (fun i j k hi hj hjx hjb hk hkx => by
      obtain ⟨_, hjr⟩ := hxc j k hk hkx
      rw [hjr] at hj hjb
      exact absurd hjb (hrb i (mem_children_iff.mp hj).2))
    (fun i h => h.elim) (fun i h => h) (fun i c _ _ h => h.elim) (fun i j c _ _ _ _ _ h => h.elim)
    (fun c hc _ _ hd => hDvNil c hc hd) (fun c hc hw _ hd => hCLnil c hc hw (hDvNil c hc hd))
    hCLnil (fun i hi hns _ hD hv => hOS i hi hns hD hv) hVSh (bdxu_absX hAbs) bdxu_up bdxu_F hNB hSeed hHA
    (fun i h => by rcases h with h | h; exact h.2; exact absurd h.1 (by decide)) hOTout
    (fun _ i _ h => h.elim)
    (fun _ i _ hs => by
      rcases hs with (⟨_, rfl⟩ | ⟨h, _⟩) | h
      · exact hsdec
      · cases h
      · exact h.elim)
    hGN hR01 hR12 h00 (fun j hj0 hj => by
      have := e0_NQ_pos (d1 := d1) (qp := 0) hlen hL hA hp hL hd0e hn2 hj0 (by rw [hlN] at hj; exact hj)
      omega)
    (by have := anc0_e0_lt hA (by omega); omega) hRD (fun i _ h => h.elim)


end

section
variable {M : Mat} {r L d0 d1 n : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
  (hp : par M 0 (r + L) = some r) (hd0e : entry M 0 (r + L) = entry M 0 r + d0) (hn2 : 2 ≤ n)
  (hXu : ∀ i, upg M i ≠ some (r + L)) (hXb : col M (r + L) ≠ bump M r)
  (hrb : ∀ p, par M 0 r = some p → col M r ≠ bump M p)
  (he2r : entry M 2 r = 0)
  (hIU : ∀ c, c < r + L → topped M c = true → isUpg (TRIO.gexp M r L d0 d1 n) c = isUpg M c)
include hlen hL hp hd0e hn2 hXu hXb hrb he2r hIU

/-- **`t = 2`, `q = r`, the main case: Good3 of `M[n]` before `x`.** -/
theorem t2_qr_monoXU (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M)
    (hUAB : UAB M) (hR12 : R12 M) (hBE : BumpE2 M) (hR01 : R01 M) (h00 : entry M 0 0 = 0)
    {ρ σ : Valn} {rkM : Bool → Nat → Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
    {rkN : Bool → Nat → Nat} (hCN : Cons (TRIO.gexp M r L d0 d1 n) σ)
    (hRN : Rk (TRIO.gexp M r L d0 d1 n) rkN)
    (hF : FrameClosed M ρ) (hFO : FrameOT M ρ) (hVS : VSmallF M ρ) (hTD : BumpTermDec M ρ)
    (hKD : BumpKidsDec M ρ)
    (hAbs : AbsWNxU M (TRIO.gexp M r L d0 d1 n) (r + L) ρ σ)
    (hNB : NotBumpKidXU M (TRIO.gexp M r L d0 d1 n) (r + L) ρ σ)
    (hxcN : Counted (TRIO.gexp M r L d0 d1 n) r (r + L))
    (hHA : T2HardA M (TRIO.gexp M r L d0 d1 n) (r + L) r ρ σ)
    (hOTout : ∀ b j, r + L ≤ j → j < (TRIO.gexp M r L d0 d1 n).length → isOT (valB σ b j) = true)
    (hseed : Lhd z (σ.o r) (ρ.o r) ∧ isOT (σ.o r) = true)
    (hsdec : (cvals (TRIO.gexp M r L d0 d1 n) σ r).Pairwise (fun a b => b ≤ a))
    (hGN : Good3 (TRIO.gexp M r L d0 d1 n) σ) :
    ∀ i, i < r + L → σ.v i ≤ ρ.v i := by
  set N := TRIO.gexp M r L d0 d1 n with hN
  set S : Bool → Nat → Prop := fun b i => b = true ∧ i = r with hS
  have hXbD : ∀ p, par M 0 (r + L) = some p → col M (r + L) ≠ bump M p := by
    intro p h'; rw [hp] at h'; cases h'; exact hXb
  have hx : r + L + 1 = M.length := hlen
  have hlN : N.length = r + n * L := TRIO.gexp_length hlen
  have hnL2 : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn2
  have hoff := t2_off hlen hL hp hd0e hn2 hXu hXb hrb he2r hIU hC hCN hRN
  have hiff : ∀ b i, i < r + L → (DepS M S b i ↔ DepX M (r + L) b i) :=
    fun b i hi => depS_iff_depX hlen hL hp hXu hXb hrb hi
  have hbumpN : ∀ i, i < r + L → bump N i = bump M i := fun i hi => by
    unfold bump; rw [entry_gexp_pre hlen (by omega) 0 hi, entry_gexp_pre hlen (by omega) 1 hi]
  have hcl := fun i hi => CL_N2 hlen hL hp hd0e hn2 hXu hXb he2r hIU hxcN (i := i) hi
  have hupgN : ∀ i, i < r + L → upg N i = upg M i := by
    intro i hi
    rcases Nat.lt_or_ge (i + 1) (r + L) with h | h
    · exact upg_N2_pre hlen hL hp hd0e hn2 hXu hXb he2r h
    · have : i = r + L - 1 := by omega
      rw [this]; exact upg_N2_xm1 hlen hL hp hd0e (by omega) hn2 he2r (hXu _)
  have hDvNil : ∀ c, c < r + L → DepS M S false c → CL M c = [] := by
      intro c hc hd
      unfold CL; rw [List.filter_eq_nil_iff]
      intro d hdc
      simp only [decide_eq_true_eq]
      exact uncnt_of_depvX hx hR0 hZ2 hSD hZ1 hUAT hUAB hXu hXbD hp hc
        ((hiff false c hc).mp hd) hdc
  have hCLnil : ∀ c, c < r + L → CL M c = [] → CL N c = [] := by
    intro c hc h; rw [hcl c hc]; exact h
  have hOc : ∀ i, i < r + L → ¬ S true i → DepS M S true i → ¬ DepS M S false i →
      ∃ Lc c, CL M i = Lc ++ [c] ∧ CL N i = Lc ++ [c] ∧ DepS M S true c ∧ c < r + L ∧
        ∀ d ∈ Lc, ¬ DepS M S true d ∧ d < r + L := by
      intro i hi hns hD hv
      have hir : i ≠ r := fun h => hns ⟨rfl, h⟩
      rcases hOS_t1X hx hR0 hZ2 hSD hZ1 hUAT hUAB hXu hXbD hp i hi ((hiff true i hi).mp hD) with
        ⟨hvX, _⟩ | ⟨_, Lp, c0, R, hch, hcb0, hcu0, hR, hLnd⟩
      · exact absurd ((hiff false i hi).mpr hvX) hv
      · cases hD with
        | seed h => exact absurd h hns
        | ov h => exact absurd h hv
        | @ochild _ c hc hcb hcu hdc =>
          have hcnt : Counted M i c := ⟨hcb, hcu⟩
          have hcR : ∀ d ∈ R, ¬ Counted M i d := fun d h hd => by
            rcases hR d h with h' | h'
            · exact hd.1 h'
            · exact hd.2 h'
          have hcl' := (mem_children hc).2
          have hcx : c < r + L := by
            by_contra h'
            have : c = r + L := by omega
            have hpc := (mem_children_iff.mp hc).2
            rw [this, hp] at hpc; cases hpc; exact hir rfl
          have hcc0 : c = c0 := by
            have hc' := hc
            rw [hch] at hc'
            rcases List.mem_append.mp hc' with h | h
            · exact absurd ((hiff true c hcx).mp hdc) (hLnd c h hcnt)
            · rcases List.mem_cons.mp h with h | h
              · exact h
              · exact absurd hcnt (hcR c h)
          rw [← hcc0] at hch
          obtain ⟨hLs, _⟩ := sib_order (children_sorted M i) hch
          have hclM : CL M i = Lp.filter (fun d => decide (Counted M i d)) ++ [c] := by
            unfold CL
            rw [hch, List.filter_append, List.filter_cons, if_pos (by simpa using hcnt)]
            have : R.filter (fun d => decide (Counted M i d)) = [] := by
              rw [List.filter_eq_nil_iff]; intro d hd; simpa using hcR d hd
            rw [this]
          refine ⟨_, c, hclM, by rw [hcl i hi, hclM], hdc, hcx, fun d hd => ?_⟩
          have hd' := List.mem_filter.mp hd
          have hdc' : Counted M i d := by simpa using hd'.2
          have := hLs d hd'.1
          exact ⟨fun h => hLnd d hd'.1 hdc' ((hiff true d (by omega)).mp h), by omega⟩
  have hVc : ∀ i, i < r + L → ¬ S false i → DepS M S false i →
      entry N 1 i = entry M 1 i ∧ entry N 2 i = entry M 2 i ∧ par N 1 i = par M 1 i ∧
      (∀ m, par M 1 i = some m → ¬ DepS M S false m) ∧ upg N i = upg M i ∧
      (∀ k, upg M i = some k → DepS M S false k → k < r + L) ∧
      (entry M 2 i ≠ 0 → ∃ Lb Kb j k, children M i = Lb ++ [j] ∧ children N i = Lb ++ [j] ∧
        col M j = bump M i ∧ col N j = bump N i ∧ children M j = Kb ++ [k] ∧
        children N j = Kb ++ [k] ∧ k < r + L ∧ entry N 1 k = entry M 1 k ∧
        (∀ d ∈ Kb, ¬ DepS M S true d ∧ d < r + L) ∧
        (∀ d ∈ Lb, ∀ e ∈ children M d, ¬ DepS M S true e) ∧
        (∀ d ∈ Lb, bumpTerm N σ i d = bumpTerm M ρ i d)) := by
      intro i hi _ hD
      have hDX := (hiff false i hi).mp hD
      obtain ⟨he1, hpnd, hcase⟩ := dv_shapeX hx hR0 hZ2 hSD hZ1 hUAT hUAB hXu hXbD hp hi hDX
      refine ⟨entry_gexp_pre hlen (by omega) 1 hi, entry_gexp_pre hlen (by omega) 2 hi,
        par_gexp_pre hlen (by omega) 1 hi,
        fun m hm h => hpnd m hm ((hiff false m (by have := par_lt M 1 i m hm; omega)).mp h),
        hupgN i hi, fun k hk _ => ?_, fun h2 => ?_⟩
      · have hkl := upg_lt (by omega) hk
        have hkx : k ≠ r + L := fun h' => hXu i (h' ▸ hk)
        omega
      · rcases hcase with ⟨h2', _⟩ | ⟨_, Lb, Kb, j, k, hch, hjb, hchj, hdk, hKnd, hLnd⟩
        · exact absurd h2' h2
        · have hj : j ∈ children M i := by rw [hch]; simp
          have hjl := (mem_children hj).2
          have hjx : j < r + L := by
            by_contra h'
            have : j = r + L := by omega
            have h' := (mem_children_iff.mp hj).2; rw [this, hp] at h'; cases h'
            rw [this] at hjb; exact hXb hjb
          have hk : k ∈ children M j := by rw [hchj]; simp
          have hkl := (mem_children hk).2
          have hkx : k < r + L := by
            by_contra h'
            have : k = r + L := by omega
            have hpk := (mem_children_iff.mp hk).2
            rw [this, hp] at hpk; cases hpk
            exact hrb i (mem_children_iff.mp hj).2 hjb
          have hKk : ∀ d ∈ Kb, d < k := (sib_order (children_sorted M j) (R := []) (by rw [hchj])).1
          have hLj : ∀ d ∈ Lb, d < j := (sib_order (children_sorted M i) (R := []) (by rw [hch])).1
          refine ⟨Lb, Kb, j, k, hch, by rw [children_N2 hlen hL hp hd0e (by omega) hn2 hi, hch], hjb,
            by rw [col_gexp_pre hlen (by omega) hjx, hbumpN i hi]; exact hjb, hchj,
            by rw [children_N2 hlen hL hp hd0e (by omega) hn2 hjx, hchj], hkx,
            entry_gexp_pre hlen (by omega) 1 hkx,
            fun d hd => ⟨fun h => hKnd d hd ((hiff true d (by have := hKk d hd; omega)).mp h),
              by have := hKk d hd; omega⟩,
            fun d hd e he h => (hLnd d hd e he).2 ((hiff true e (hLnd d hd e he).1).mp h),
            fun d hd => ?_⟩
          have hdj := hLj d hd
          apply bumpTerm_eq_of
          · rw [col_gexp_pre hlen (by omega) (by omega), hbumpN i hi]
          · intro _
            rw [children_N2 hlen hL hp hd0e (by omega) hn2 (by omega)]
            apply List.map_congr_left
            intro e he
            have hex := (hLnd d hd e he).1
            exact (hoff e hex).1 (fun h => (hLnd d hd e he).2 ((hiff true e hex).mp h))
  have hxnbN : ∀ i, col N (r + L) ≠ bump N i := by
    intro i h'
    have : entry N 2 (r + L) = (col N (r + L)).2.2 := rfl
    rw [h', (entry_xprime hlen hL hp hd0e (by omega) hn2).1, he2r] at this; simp [bump] at this
  have hupgK : ∀ i k, i < r + L → upg M i = some k → ∀ j ∈ children N k, col N j = bump N k →
      ∀ k' ∈ children N j, k' < r + L → j ∈ children M k ∧ col M j = bump M k ∧ k' ∈ children M j := by
    intro i k hi hk j hj hjb k' hk' _
    have hkx : k < r + L := by
      have := upg_le hk
      have hkx : k ≠ r + L := fun h' => hXu i (h' ▸ hk)
      omega
    have hjM : j ∈ children M k := by rw [← children_N2 hlen hL hp hd0e (by omega) hn2 hkx]; exact hj
    have hjx : j < r + L := by
      have := (mem_children hjM).2
      rcases Nat.lt_or_ge j (r + L) with h | h
      · exact h
      · exfalso; rw [show j = r + L by omega] at hjb; exact hxnbN k hjb
    refine ⟨hjM, by rw [← col_gexp_pre (d0 := d0) (d1 := d1) (m := n) hlen (by omega) hjx, ← hbumpN k hkx]; exact hjb, ?_⟩
    rw [← children_N2 hlen hL hp hd0e (by omega) hn2 hjx]; exact hk'
  have hdlR := deps_lhd_otXU (Bd := BdXU M (TRIO.gexp M r L d0 d1 n) ρ σ (r + L)) (S := S) (W := fun _ _ => False) (bnd := r + L) hC hG hCN hRM (by omega)
    (by rw [hlN]; omega)
    hF hFO hVS hTD hKD (hHA.sv S (fun i h => h.2)) (hHA.1.1.toS S (r + L)) hHA.1.2.1 hoff hOTout (fun _ h => h)
    (fun _ _ _ _ h => h.elim) (fun _ _ _ _ _ _ _ _ h => h.elim) (fun _ _ h => h.elim)
    (by
      rintro b i ⟨hb, hi'⟩ _ _ _
      subst hb
      rw [hi']
      exact hseed)
    (hHA.seed S (fun i h => h.2)) (hHA.re S (fun i h => h.2))
    (fun c hc _ _ hv => hDvNil c hc hv) (fun c hc _ hv => hCLnil c hc (hDvNil c hc hv))
    (fun c hc _ h => hCLnil c hc h) (fun i hi hns _ hD hv => hOc i hi hns hD hv) hVc hupgK (bdxu_absX hAbs) bdxu_up bdxu_F hNB
  have hdl : ∀ b i, DepS M S b i → i < r + L → ¬ False → PX M (BdXU M (TRIO.gexp M r L d0 d1 n) ρ σ (r + L)) ρ σ b i :=
    fun b i hD hi hW => (hdlR b i hD hi hW).1
  intro i hi
  by_cases hd : DepS M S false i
  · exact le_of_lt (hdl false i hd hi id).lt
  · rw [(hoff i hi).2 hd]

end

section
variable {M : Mat} {r L d0 d1 n qp : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
  (hA : Anc0 M r (r + L)) (hp : par M 0 (r + L) = some (r + qp)) (hqp : qp < L)
  (hd0e : entry M 0 (r + L) = entry M 0 r + d0) (hn2 : 2 ≤ n)
  (hxb : col M (r + L) = bump M (r + qp)) (hBE : BumpE2 M)
include hlen hL hA hp hqp hd0e hn2 hxb hBE

omit hBE in
/-- **`t = 2`, `q ≠ r`: Good3 of `M[n]` before `x`.** -/
theorem t2_qn_monoXU (hBE : BumpE2 M) (hZ2 : Z2 M) (hUAT : UAT M) (hR12 : R12 M) (hR01 : R01 M)
    (h00 : entry M 0 0 = 0) (he2r : entry M 2 r = 0) {pq : Nat} (hpq : par M 0 (r + qp) = some pq)
    (hqb : col M (r + qp) ≠ bump M pq) (he2pq : entry M 2 pq = 0) (hCLq : CL M (r + qp) = [])
    (hpqCL : CL M pq ≠ [])
    (hIUt : ∀ c, c < r + L → c ≠ r + qp → topped M c = true → isUpg (TRIO.gexp M r L d0 d1 n) c = isUpg M c)
    -- the shape of `D` in `M`
    (hP1q : ∀ m, par M 1 (r + qp) = some m → ¬ DepS M (SQ (r + qp) pq) false m)
    (hqL : ∀ d ∈ children M (r + qp), col M d = bump M (r + qp) → ∀ e ∈ children M d,
      ¬ DepS M (SQ (r + qp) pq) true e)
    (hDvNil : ∀ c, c < r + L → DepS M (SQ (r + qp) pq) false c → CL M c = [])
    (hOS : ∀ i, i < r + L → ¬ SQ (r + qp) pq true i → ¬ WQ (r + qp) true i →
      DepS M (SQ (r + qp) pq) true i → ¬ DepS M (SQ (r + qp) pq) false i →
      ∃ L c R, children M i = L ++ c :: R ∧ Counted M i c ∧ DepS M (SQ (r + qp) pq) true c ∧
        (∀ d ∈ R, ¬ Counted M i d) ∧ (∀ d ∈ L, Counted M i d → ¬ DepS M (SQ (r + qp) pq) true d))
    (hVSh : ∀ i, i < r + L → ¬ SQ (r + qp) pq false i → DepS M (SQ (r + qp) pq) false i →
      (∀ m, par M 1 i = some m → ¬ DepS M (SQ (r + qp) pq) false m) ∧
      (entry M 2 i ≠ 0 → ∃ Lb Kb j k, children M i = Lb ++ [j] ∧ col M j = bump M i ∧
        children M j = Kb ++ [k] ∧ (∀ d ∈ Kb, ¬ DepS M (SQ (r + qp) pq) true d) ∧
        (∀ d ∈ Lb, ∀ e ∈ children M d, ¬ DepS M (SQ (r + qp) pq) true e)))
    -- values
    {ρ σ : Valn} {rkM rkN : Bool → Nat → Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
    (hCN : Cons (TRIO.gexp M r L d0 d1 n) σ) (hRN : Rk (TRIO.gexp M r L d0 d1 n) rkN)
    (hF : FrameClosed M ρ) (hFO : FrameOT M ρ) (hVS : VSmallF M ρ) (hTD : BumpTermDec M ρ)
    (hKD : BumpKidsDec M ρ)
    (hAbs : AbsWNxU M (TRIO.gexp M r L d0 d1 n) (r + L) ρ σ)
    (hNB : NotBumpKidXU M (TRIO.gexp M r L d0 d1 n) (r + L) ρ σ)
    (hHA : T2HardA M (TRIO.gexp M r L d0 d1 n) (r + L) pq ρ σ)
    (hOTout : ∀ b j, r + L ≤ j → j < (TRIO.gexp M r L d0 d1 n).length → isOT (valB σ b j) = true)
    (hvqot : isOT (σ.v (r + qp)) = true)
    (hseed : Lhd z (σ.o pq) (ρ.o pq) ∧ isOT (σ.o pq) = true)
    (hsdec : (cvals (TRIO.gexp M r L d0 d1 n) σ pq).Pairwise (fun a b => b ≤ a))
    (hqot : isOT (σ.o (r + qp)) = true)
    (hqdec : (cvals (TRIO.gexp M r L d0 d1 n) σ (r + qp)).Pairwise (fun a b => b ≤ a))
    (hGN : Good3 (TRIO.gexp M r L d0 d1 n) σ) :
    ∀ i, i < r + L → σ.v i ≤ ρ.v i := by
  have hlN : (TRIO.gexp M r L d0 d1 n).length = r + n * L := TRIO.gexp_length hlen
  have hnL2 : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn2
  have hqx : r + qp < r + L := by omega
  have hqM : r + qp < M.length := by omega
  have hxq : r + L ∈ children M (r + qp) := mem_children_iff.mpr ⟨by omega, hp⟩
  have hpqq : pq < r + qp := par_lt M 0 _ _ hpq
  have he2q := e2_q hlen hp hxb hBE
  have he1q : entry M 1 (r + qp) ≠ 0 := by
    have h1 : entry M 1 (r + L) = entry M 1 (r + qp) :=
      e1_of_col (show col M (r + L) = (entry M 0 (r + qp) + 1, entry M 1 (r + qp), 1) from hxb)
    intro h0; rw [← h1] at h0; have := hR12 _ h0; have := e2_x hxb; omega
  have hxN2 : entry (TRIO.gexp M r L d0 d1 n) 2 (r + L) = 0 := by
    rw [(entry_xprimeQ hlen hL hA hp hqp hd0e (by omega) hn2).1, he2r]
  have hcolN : ∀ i, i < r + L → col (TRIO.gexp M r L d0 d1 n) i = col M i := fun i hi => col_gexp_pre hlen (by omega) hi
  have hbumpN : ∀ i, i < r + L → bump (TRIO.gexp M r L d0 d1 n) i = bump M i := fun i hi => by
    unfold bump; rw [entry_gexp_pre hlen (by omega) 0 hi, entry_gexp_pre hlen (by omega) 1 hi]
  have hchN : ∀ i, i < r + L → children (TRIO.gexp M r L d0 d1 n) i = children M i :=
    fun i hi => children_N2Q hlen hL hA hp hqp hd0e (by omega) hn2 hi
  have hnu : upg M (r + L - 1) ≠ some (r + L) := fun h =>
    upg_not_x hlen hA hp hxb hBE h (le_refl _) (by omega)
  have hupgN : ∀ i, i < r + L → upg (TRIO.gexp M r L d0 d1 n) i = upg M i := fun i hi =>
    upg_NQ hlen hL hA hp hqp hd0e hn2 he2r hnu hi
  have hxc : ∀ i c, c ∈ children M i → r + L ≤ c → c = r + L ∧ i = r + qp := by
    intro i c hc hcx
    have := (mem_children hc).2
    have hcx' : c = r + L := by omega
    refine ⟨hcx', ?_⟩
    have h' := (mem_children_iff.mp hc).2; rw [hcx', hp] at h'; exact (Option.some.inj h').symm
  have hcntS : ∀ i c, i < r + L → i ≠ pq → c ∈ children M i → c < r + L →
      (Counted (TRIO.gexp M r L d0 d1 n) i c ↔ Counted M i c) := by
    intro i c hi hipq hc hcx
    apply counted_NQ hlen hL hA hp hqp hd0e hn2 hxb hIUt hi hcx
    intro h; apply hipq
    have h' := (mem_children_iff.mp hc).2; rw [h, hpq] at h'; exact (Option.some.inj h').symm
  have hbjN : ∀ i j, i < r + L → j ∈ children (TRIO.gexp M r L d0 d1 n) i → r + L ≤ j → col (TRIO.gexp M r L d0 d1 n) j ≠ bump (TRIO.gexp M r L d0 d1 n) i := by
    intro i j hi hj hjx hb
    have hjl := (mem_children hj).2
    rw [hlN] at hjl
    rcases par0_tail2Q hlen hL hA hp hqp hd0e (by omega) hjx hjl with ⟨hjx', _⟩ | ⟨p', hp', hp'1, _⟩
    · rw [hjx'] at hb
      have := e2_of_col (show col (TRIO.gexp M r L d0 d1 n) (r + L) = (entry (TRIO.gexp M r L d0 d1 n) 0 i + 1, entry (TRIO.gexp M r L d0 d1 n) 1 i, 1) from hb)
      omega
    · rw [(mem_children_iff.mp hj).2] at hp'; cases hp'; omega
  have hoff := t2_off_gen (S := SQ (r + qp) pq) (bnd := r + L) hC hCN hRN (by omega) (by rw [hlN]; omega)
    (fun i hi _ => hchN i hi) (DepS.ov (DepS.seed (Or.inl ⟨rfl, rfl⟩)))
    (Or.inr (DepS.seed (Or.inl ⟨rfl, rfl⟩))) (fun i hq hb => by have h' := (mem_children_iff.mp hq).2; rw [hpq] at h'; cases h'; exact hqb hb)
    (fun y i hi => entry_gexp_pre hlen (by omega) y hi) (fun i hi => par_gexp_pre hlen (by omega) 1 hi)
    (fun i hi _ => hupgN i hi)
    (fun i c hi hd hc hcx => hcntS i c hi (fun h => hd (DepS.seed (Or.inr ⟨rfl, h⟩))) hc hcx)
    (fun i c hi hc hcx => by
      obtain ⟨_, rfl⟩ := hxc i c hc hcx
      exact DepS.ov (DepS.seed (Or.inl ⟨rfl, rfl⟩)))
    (fun i k hi hk hkx => (upg_not_x hlen hA hp hxb hBE hk hkx hi).elim)
    hbjN
    (fun i j hi hj hjx _ => by
      obtain ⟨_, rfl⟩ := hxc i j hj hjx
      exact DepS.seed (Or.inl ⟨rfl, rfl⟩))
    (fun i j k hi hj hjx hjb hk hkx => by
      obtain ⟨_, rfl⟩ := hxc j k hk hkx
      have h' := (mem_children_iff.mp hj).2; rw [hpq] at h'; cases h'
      exact absurd hjb hqb)
  -- the seed `v(q)`
  have hcqM : children M (r + qp) =
      (children M (r + qp)).filter (fun d => decide (d < r + L)) ++ [r + L] :=
    split_last_max _ _ (children_sorted M _) hxq (fun d hd => by have := (mem_children hd).2; omega)
  have hvq : Lhd z (σ.v (r + qp)) (ρ.v (r + qp)) := by
    apply v_bump_lost (L := (children M (r + qp)).filter (fun d => decide (d < r + L))) (j := r + L)
      hC hG hCN hqM (by rw [hlN]; omega) he1q (by omega)
      (entry_gexp_pre hlen (by omega) 1 hqx) (entry_gexp_pre hlen (by omega) 2 hqx)
    · rw [par_gexp_pre hlen (by omega) 1 hqx]
      cases hm : par M 1 (r + qp) with
      | none => rfl
      | some m =>
        show σ.v m = ρ.v m
        exact (hoff m (by have := par_lt M 1 _ m hm; omega)).2 (hP1q m hm)
    · exact hcqM
    · rw [hchN _ hqx]; exact hcqM
    · intro d hd
      have hdx : d < r + L := by have := (List.mem_filter.mp hd).2; simpa using this
      have hdM : d ∈ children M (r + qp) := (List.mem_filter.mp hd).1
      apply bumpTerm_eq_of
      · rw [hcolN d hdx, hbumpN _ hqx]
      · intro hb
        rw [hchN d hdx]
        apply List.map_congr_left
        intro e he
        have hex : e < r + L := by
          have hel := (mem_children he).2
          by_contra h'
          have hex' : e = r + L := by omega
          have h'' := (mem_children_iff.mp he).2
          rw [hex', hp] at h''
          have hdq : d = r + qp := (Option.some.inj h'').symm
          have := (mem_children hdM).1
          omega
        exact (hoff e hex).1 (hqL d hdM hb e he)
    · unfold bumpTerm; rw [if_pos hxb, children_last_nil hlen]; exact omega_z
    · unfold bumpTerm
      rw [if_neg]
      intro hb
      have := e2_of_col (show col (TRIO.gexp M r L d0 d1 n) (r + L) = (entry (TRIO.gexp M r L d0 d1 n) 0 (r + qp) + 1, entry (TRIO.gexp M r L d0 d1 n) 1 (r + qp), 1) from hb)
      omega
  have hCLnil : ∀ c, c < r + L → ¬ WQ (r + qp) true c → CL M c = [] → CL (TRIO.gexp M r L d0 d1 n) c = [] := by
    intro c hc hw hcl
    by_cases hcpq : c = pq
    · exact (hpqCL (by rw [← hcpq]; exact hcl)).elim
    · have hcq : c ≠ r + qp := fun h => hw ⟨rfl, h⟩
      unfold CL at hcl ⊢
      rw [hchN c hc, ← hcl]
      apply List.filter_congr
      intro d hd
      have hdx : d < r + L := by
        have := (mem_children hd).2
        by_contra h'
        exact hcq (hxc c d hd (by omega)).2
      simp only [hcntS c d hc hcpq hd hdx]
  have hSeed : ∀ b i, SQ (r + qp) pq b i → i < r + L → DepS M (SQ (r + qp) pq) b i →
      (∀ i, i < r + L → (¬ DepS M (SQ (r + qp) pq) true i → σ.o i = ρ.o i) ∧
        (¬ DepS M (SQ (r + qp) pq) false i → σ.v i = ρ.v i)) →
      (∀ b' i', rkM b' i' < rkM b i → DepS M (SQ (r + qp) pq) b' i' → i' < r + L →
        ¬ WQ (r + qp) b' i' → PX M (BdXU M (TRIO.gexp M r L d0 d1 n) ρ σ (r + L)) ρ σ b' i') →
      Lhd z (valB σ b i) (valB ρ b i) ∧ isOT (valB σ b i) = true := by
    rintro b i (⟨hb, hi'⟩ | ⟨hb, hi'⟩) _ _ _ _
    · subst hb; rw [hi']; exact ⟨hvq, hvqot⟩
    · subst hb; rw [hi']
      exact hseed
  -- the weak call `o(q)`
  have hWle : ∀ i, i < r + L → WQ (r + qp) true i → σ.o i ≤ ρ.o i := by
    intro i _ hw
    obtain ⟨-, hi⟩ := hw
    rw [hi]
    have hvot := hG.ot_v (r + qp) hqM
    rw [o_of_no_counted hC hqM hvot (no_cnt_of_cl_nil hCLq)]
    obtain ⟨y, hy⟩ := o_psi_sub hCN (show r + qp < (TRIO.gexp M r L d0 d1 n).length by rw [hlN]; omega)
    rw [hy, sf_ot (hGN.ot_v _ (by rw [hlN]; omega))]
    exact le_of_lt (psi_lt_psi_z_iff.mpr (Or.inl hvq.1))
  -- the roots
  have hRD : ∀ R, R < r + L → Anc0 M R (r + L) → col M R = (0, 0, 0) →
      DepS M (SQ (r + qp) pq) true R ∧ ¬ WQ (r + qp) true R := by
    intro R hR hRA hR0
    have he2R : entry M 2 R = 0 := e2_of_col hR0
    have hRq : R ≠ r + qp := by intro h; rw [h] at he2R; omega
    have hRq' : Anc0 M R (r + qp) := anc0_par hRA (by omega) hp
    have hRpq : Anc0 M R pq := anc0_par hRq' hRq hpq
    refine ⟨?_, fun h => hRq h.2⟩
    apply path_upS hUAT hZ2 hR12 hBE (pq - R) R pq (le_refl _) (by omega) hRpq (ne_of_e2z he2pq)
      (DepS.seed (Or.inr ⟨rfl, rfl⟩))
    intro t _ htpq
    have := htpq.le
    exact ⟨r + L, by omega, Anc0.step hp (Anc0.step hpq (Anc0.refl pq)), not_anc_out (by omega) (by omega)⟩
  exact t2_assembleMonoXU (Bd := BdXU M (TRIO.gexp M r L d0 d1 n) ρ σ (r + L)) (S := SQ (r + qp) pq) (W := WQ (r + qp)) (bnd := r + L) hC hG hRM hCN hRN
    hF hFO hVS hTD hKD hlen (by rw [hlN]; omega) hchN
    (Or.inr ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun i hq hb => by have h' := (mem_children_iff.mp hq).2; rw [hpq] at h'; cases h'; exact hqb hb)
    (fun y i hi => entry_gexp_pre hlen (by omega) y hi) (fun i hi => par_gexp_pre hlen (by omega) 1 hi)
    (fun i hi _ => hupgN i hi)
    (fun i c hi hd hc hcx => hcntS i c hi (fun h => hd (Or.inr ⟨rfl, h⟩)) hc hcx)
    (fun i c hi hc hcx => by obtain ⟨_, rfl⟩ := hxc i c hc hcx; exact Or.inr ⟨rfl, rfl⟩)
    (fun i k hi hk hkx => (upg_not_x hlen hA hp hxb hBE hk hkx hi).elim)
    hbjN
    (fun i j hi hj hjx _ => by obtain ⟨_, rfl⟩ := hxc i j hj hjx; exact Or.inl ⟨rfl, rfl⟩)
    (fun i j k hi hj hjx hjb hk hkx => by
      obtain ⟨_, rfl⟩ := hxc j k hk hkx
      have h' := (mem_children_iff.mp hj).2; rw [hpq] at h'; cases h'
      exact absurd hjb hqb)
    (fun i h => by obtain ⟨-, hi⟩ := h; rw [hi]; exact DepS.ov (DepS.seed (Or.inl ⟨rfl, rfl⟩)))
    (fun i h => by cases h.1)
    (fun i c hc _ h => by
      obtain ⟨-, hc'⟩ := h
      have h' := (mem_children_iff.mp hc).2; rw [hc', hpq] at h'; cases h'
      exact Or.inr ⟨rfl, rfl⟩)
    (fun i j c _ _ hj hjb hc h => by
      obtain ⟨-, hc'⟩ := h
      have h' := (mem_children_iff.mp hc).2; rw [hc', hpq] at h'; cases h'
      have := e2_of_col (show col M _ = (entry M 0 i + 1, entry M 1 i, 1) from hjb)
      omega)
    (fun c hc _ _ hd => hDvNil c hc hd) (fun c hc hw _ hd => hCLnil c hc hw (hDvNil c hc hd))
    hCLnil hOS hVSh (bdxu_absX hAbs) bdxu_up bdxu_F hNB hSeed hHA
    (fun i h => by rcases h with h | h; exact absurd h.1 (by decide); exact h.2) hOTout
    (fun _ i _ h => by obtain ⟨-, hi⟩ := h; rw [hi]; exact hqot)
    (fun _ i _ hs => by
      rcases hs with (⟨h, _⟩ | ⟨_, hi⟩) | ⟨_, hi⟩
      · cases h
      · rw [hi]; exact hsdec
      · rw [hi]; exact hqdec)
    hGN hR01 hR12 h00 (fun j hj0 hj => by
      have := e0_NQ_pos (d1 := d1) hlen hL hA hp hqp hd0e hn2 hj0 (by rw [hlN] at hj; exact hj)
      omega)
    (by have := anc0_e0_lt hA (by omega); omega) hRD hWle


end

theorem t2_monoV3U {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hRes : T2BelowAtV3U M ρ)
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (D : DropV3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r) :
    ∀ n, 2 ≤ n → (∀ m, 1 ≤ m → m < n → ∀ τ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) m) τ → Good3 (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) m) τ) →
      ∀ σ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ →
      (∀ j, r + L ≤ j → j < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n).length → isOT (σ.o j) = true ∧ isOT (σ.v j) = true) →
      Good3 (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ →
      ∀ i, i < r + L → σ.v i ≤ ρ.v i := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  have hrx : r < r + L := par_lt M 2 _ r hr
  have hlen2 : 2 ≤ M.length := by omega
  have hL : M.length - 1 = r + L := by omega
  have hL0 : 0 < L := by omega
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  have hd0e : entry M 0 (r + L) = entry M 0 r + (entry M 0 (r + L) - entry M 0 r) := by
    have := anc0_e0_lt hA (by omega); omega
  obtain ⟨he2r, h1lt⟩ := par2_facts I.z2 (by omega) hr
  have hxbr : col M (r + L) ≠ bump M r := fun h => by
    have := e1_of_col (show col M (r + L) = (entry M 0 r + 1, entry M 1 r, 1) from h); omega
  have hXu_of : upg M (r + L - 1) ≠ some (r + L) → ∀ i, upg M i ≠ some (r + L) := by
    intro hux i hu
    obtain ⟨_, _, _, _, hcase⟩ := upg_spec hu
    have hi : i < M.length := by
      by_contra h
      exact (upg_e12 hu).1 (entry_out (by omega) 1)
    rcases hcase with h | ⟨_, h⟩
    · exact hux (by rw [show r + L - 1 = i by omega]; exact hu)
    · omega
  have hrb : ∀ p, par M 0 r = some p → col M r ≠ bump M p := fun p _ h => by
    have := e2_of_col (show col M r = (entry M 0 p + 1, entry M 1 p, 1) from h); omega
  have hrU : isUpg M r = false := by
    cases h : isUpg M r with
    | false => rfl
    | true =>
      exfalso
      unfold isUpg at h
      obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
      have := upg_target_e2 (of_decide_eq_true hk); omega
  have hrcl_of : par M 0 (r + L) = some r → upg M (r + L - 1) ≠ some (r + L) → CL M r ≠ [] := by
    intro hq hux hnil
    have hcnt : Counted M r (r + L) := ⟨hxbr, by rw [isUpg_x_false (hXu_of hux)]; simp⟩
    have hxin : r + L ∈ CL M r := by
      unfold CL; rw [List.mem_filter]
      exact ⟨mem_children_iff.mpr ⟨by omega, hq⟩, by simpa using hcnt⟩
    rw [hnil] at hxin; simp at hxin
  have hexp : ∀ n, expand M n = TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n := by
    intro n
    have h := expand_eq_gexp M n hlen2 hzT (by rw [h2]; rw [hL]; exact hr)
    rw [h2, hL] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  -- the valuation of `M.take x`
  have hRk1 : Rk (M.take (r + L)) rk := rk_take (by omega) I.rank (hcnt_t1 hlen I.r0p I.z2 I.sd I.z1 I.uat)
  have hC1 : Cons (M.take (r + L)) (drop1 M (r + L) rk) := cons_of_rk hRk1
  have hdrop : ∀ i, i < r + L → PO ρ (drop1 M (r + L) rk) i ∧ PV2 M ρ (drop1 M (r + L) rk) i := by
    have := D.1; rw [hL] at this; exact this
  have hG1 : Good3 (M.take (r + L)) (drop1 M (r + L) rk) :=
    good3_take2 (by omega) I.r0p I.z2 I.sd I.z1 I.uat I.uab I.cons I.good hC1 hRk1 hdrop
  obtain ⟨q, hq⟩ := par0_of_anc hA (by omega)
  have hrq : r ≤ q := (anc0_par hA (by omega) hq).le
  have hqx : q < r + L := par_lt M 0 _ q hq
  -- `n ≥ 2`
  intro n hn hGP σ hCN hOTx hGN
  obtain ⟨rkN, hRN⟩ : ∃ rkN, Rk (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n) rkN := by
    obtain ⟨rk', h'⟩ := rk_expand_t2 hX hJ hz h2 I.rank n (by omega)
    rw [hexp n] at h'; exact ⟨rk', h'⟩
  have hOTout : ∀ b j, r + L ≤ j → j < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n).length → isOT (valB σ b j) = true := by
    intro b j h1 h2'
    cases b
    · exact (hOTx j h1 h2').2
    · exact (hOTx j h1 h2').1
  obtain ⟨hHard, hSeedP, hW, hAbsN, hNB⟩ := hRes r L hlen hr n hn hGP σ hCN hOTout
  have hT : (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n).take
      (r + L) = M.take (r + L) := gexp_take_x hlen (by omega)
  have hUN : UAT (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) := by
    rw [← hexp n]; exact (sInvX_expand hX n).toSInv.uat
  have hlN := TRIO.gexp_length (M := M) (j0 := r) (Lb := L) (d0 := entry M 0 (r + L) - entry M 0 r)
    (d1 := entry M 1 (r + L) - entry M 1 r) (n := n) hlen
  have hnL : L ≤ n * L := Nat.le_mul_of_pos_left L (by omega)
  have hcolN : ∀ d, d < r + L →
      col (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) d = col M d :=
    fun d hd => col_gexp_pre hlen (by omega) hd
  have hbN : ∀ c, c < r + L →
      bump (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) c = bump M c :=
    fun c hc => by unfold bump; rw [entry_gexp_pre hlen (by omega) 0 hc, entry_gexp_pre hlen (by omega) 1 hc]
  have hkx : ∀ i j k, i < r + L → j ∈ children M i → col M j = bump M i → k ∈ children M j → k < r + L := by
    intro i j k hi hj hjb hk
    have hkl := (mem_children hk).2
    by_contra h'
    have hkx' : k = r + L := by omega
    have hpk := (mem_children_iff.mp hk).2
    rw [hkx', hq] at hpk
    have hjq : q = j := Option.some.inj hpk
    subst hjq
    have hpj := (mem_children_iff.mp hj).2
    have hrq' := (anc0_par hA (by omega) hq).le
    by_cases hqr' : q = r
    · rw [hqr'] at hjb; exact hrb i (by rw [← hqr']; exact hpj) hjb
    · obtain ⟨pq, hpq⟩ := par0_of_anc (anc0_par hA (by omega) hq) (fun h => hqr' h.symm)
      have hq' : par M 0 (r + L) = some (r + (q - r)) := by rw [show r + (q - r) = q by omega]; exact hq
      have hpq' : par M 0 (r + (q - r)) = some pq := by rw [show r + (q - r) = q by omega]; exact hpq
      obtain ⟨_, Tqb, _⟩ := t2_qn_struct hX hJ hlen hr hq' (by omega) hpq'
      rw [show r + (q - r) = q by omega] at Tqb
      rw [hpj] at hpq; cases hpq
      exact Tqb hjb
  by_cases hqr : q = r
  · rw [hqr] at hq
    have hAbs := hAbsN
    by_cases hux : upg M (r + L - 1) = some (r + L)
    · obtain ⟨Sp1, _, Sdv, Sos, Svsh⟩ := sv_shapes hlen hL0 hq hux (rx_of_sv hlen I.z2 I.z1 hr hux) hrb he2r
        I.r0p I.z2 I.sd I.z1 I.uat I.uab I.r12 I.be
      obtain ⟨hs1, hs2, hs3⟩ := hSeedP r (Or.inl ⟨hq, rfl⟩)
      have hIUt : ∀ c, c < r + L → topped M c = true →
          isUpg (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) c =
            isUpg M c := by
        intro c hc htM
        have hcr : c ≠ r := by
          intro hcr'
          rw [hcr'] at htM
          have hxr : r + L ∈ children M r := mem_children_iff.mpr ⟨by omega, hq⟩
          have hsplit := children_split_x hlen hxr
          unfold topped at htM; rw [hsplit] at htM; simp at htM
          exact hxbr htM
        have hch := children_N2 (d1 := entry M 1 (r + L) - entry M 1 r) hlen hL0 hq hd0e (by omega) hn hc
        apply isUpg_topped_take (by omega) (by omega) hT I.uat hUN hc _ htM
        rw [topped_eq_of hch (fun d hd => hcolN d (by
          have := (mem_children hd).2
          by_contra h'
          have hdx : d = r + L := by omega
          have := (mem_children_iff.mp hd).2; rw [hdx, hq] at this; exact hcr (Option.some.inj this).symm))
          (hbN c hc)]
        exact htM
      exact t2_sv_monoXU hlen hL0 hq hd0e hn hux I.be I.z2 I.uat I.r12 I.r01 I.e00 he2r hrb (rcl_sv hlen hq hr hux I.z2 I.z1 I.r0p I.uat I.be he2r) hIUt
        Sp1 Sdv Sos Svsh I.cons I.good I.rank hCN hRN I.fc I.fo I.vs I.td I.kd hAbs hNB (hHard r (Or.inl ⟨hq, rfl⟩)) hOTout
        ⟨hs1, hs2⟩ hs3 hGN
    · obtain ⟨hs1, hs2, hs3⟩ := hSeedP r (Or.inl ⟨hq, rfl⟩)
      have hIU : ∀ c, c < r + L → topped M c = true →
          isUpg (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) c =
            isUpg M c := by
        intro c hc htM
        apply isUpg_topped_take (by omega) (by omega) hT I.uat hUN hc _ htM
        rw [topped_N2 (d1 := entry M 1 (r + L) - entry M 1 r) hlen hL0 hq hd0e hn (hXu_of hux) hxbr he2r hc]
        exact htM
      have hxcN : Counted (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
          (entry M 1 (r + L) - entry M 1 r) n) r (r + L) := by
        have hx2 := (entry_xprime (d1 := entry M 1 (r + L) - entry M 1 r) hlen hL0 hq hd0e (by omega) hn).1
        refine ⟨fun h => ?_, fun ⟨hiu, _⟩ => ?_⟩
        · have := e2_of_col (show col _ (r + L) = (_, _, 1) from h); omega
        · unfold isUpg at hiu
          obtain ⟨k0, _, hk0⟩ := List.any_eq_true.mp hiu
          have := upg_target_e2 (of_decide_eq_true hk0); omega
      exact t2_qr_monoXU hlen hL0 hq hd0e hn (hXu_of hux) hxbr hrb he2r hIU I.r0p I.z2 I.sd I.z1 I.uat I.uab I.r12
        I.be I.r01 I.e00 I.cons I.good I.rank hCN hRN I.fc I.fo I.vs I.td I.kd hAbsN hNB hxcN (hHard r (Or.inl ⟨hq, rfl⟩)) hOTout
        ⟨hs1, hs2⟩ hs3 hGN
  · obtain ⟨pq, hpq⟩ := par0_of_anc (anc0_par hA (by omega) hq) (fun h => hqr h.symm)
    have hq' : par M 0 (r + L) = some (r + (q - r)) := by rw [show r + (q - r) = q by omega]; exact hq
    have hpq' : par M 0 (r + (q - r)) = some pq := by rw [show r + (q - r) = q by omega]; exact hpq
    obtain ⟨Txb, Tqb, Te2pq, Tclq, Tclpq⟩ := t2_qn_struct hX hJ hlen hr hq' (by omega) hpq'
    obtain ⟨Tp1, TqL, Tdv, Tos, Tvsh⟩ := qn_shapes hlen hA hq' (by omega) Txb I.be I.r0p I.z2 I.sd I.z1
      I.uat I.uab I.r12 hpq' Tqb
    have hAbs := hAbsN
    obtain ⟨hs1, hs2, hs3⟩ := hSeedP pq (Or.inr ⟨q, hq, hqr, hpq⟩)
    obtain ⟨hqot, hqdec⟩ := hW q hq hqr
    have hIUt : ∀ c, c < r + L → c ≠ r + (q - r) → topped M c = true →
        isUpg (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) c =
          isUpg M c := by
      intro c hc hcq htM
      have hch := children_N2Q (d1 := entry M 1 (r + L) - entry M 1 r) hlen hL0 hA hq' (by omega) hd0e
        (by omega) hn hc
      apply isUpg_topped_take (by omega) (by omega) hT I.uat hUN hc _ htM
      rw [topped_eq_of hch (fun d hd => hcolN d (by
        have := (mem_children hd).2
        by_contra h'
        have hdx : d = r + L := by omega
        have := (mem_children_iff.mp hd).2; rw [hdx, hq'] at this; exact hcq (Option.some.inj this).symm))
        (hbN c hc)]
      exact htM
    have hd1e : entry M 1 (r + L) = entry M 1 r + (entry M 1 (r + L) - entry M 1 r) := by omega
    have hr1 : par M 1 (r + L) = some r := par1_x_r (by omega) I.z2 I.z1 hr
    have hqb : ∀ i, par M 0 q = some i → col M q ≠ bump M i := by
      intro i hi; rw [hpq] at hi; cases hi
      have := Tqb; rwa [show r + (q - r) = q by omega] at this
    have hxb : col M (r + L) = bump M q := by
      have := Txb; rwa [show r + (q - r) = q by omega] at this
    obtain ⟨hvqot, _⟩ := vq_N hlen hL0 hA hq hd0e hn hd1e he2r h1lt hqb hr1 hqr hxb I.be I.uat hUN
      I.cons I.good hCN hRN
    have hvqot' : isOT (σ.v (r + (q - r))) = true := by rw [show r + (q - r) = q by omega]; exact hvqot
    have hqot' : isOT (σ.o (r + (q - r))) = true := by rw [show r + (q - r) = q by omega]; exact hqot
    have hqdec' : (cvals (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
        (entry M 1 (r + L) - entry M 1 r) n) σ (r + (q - r))).Pairwise (fun a b => b ≤ a) := by
      rw [show r + (q - r) = q by omega]; exact hqdec
    exact t2_qn_monoXU hlen hL0 hA hq' (by omega) hd0e hn Txb I.be I.z2 I.uat I.r12 I.r01 I.e00 he2r hpq'
      Tqb Te2pq Tclq Tclpq hIUt Tp1 TqL Tdv Tos Tvsh I.cons I.good I.rank hCN hRN
      I.fc I.fo I.vs I.td I.kd hAbs hNB (hHard pq (Or.inr ⟨q, hq, hqr, hpq⟩)) hOTout hvqot' ⟨hs1, hs2⟩ hs3 hqot' hqdec' hGN


/-- **Step monotonicity of `v` at a step of type `t = 2`**, from the residual `T2BelowAtV3U2`. -/
theorem stepMonoV3_t2 (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) :
    ∀ M ρ rk, StepCtx3 M ρ rk → col M (M.length - 1) ≠ (0, 0, 0) → TRIO.srow M (M.length - 1) = 2 →
      ∀ n, 2 ≤ n → ∀ σ rkN, Inv3V3 (expand M n) σ rkN → ∀ i, i < M.length - 1 → σ.v i ≤ ρ.v i := by
  intro M ρ rk C hz h2 n hn σ rkN IN i hi
  have hM := C.std
  have hS := C.ne
  have IW : Inv3W M ρ rk := coreW C.S C.I
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hB : T2BelowAtV3U M ρ := t2BelowAtV3U_of C hz h2 (hBXU2 M ρ rk C hz h2)
  obtain ⟨r, hr⟩ := parLast_of hX.e00 hX.r01 hX.r12 hz
  rw [h2] at hr
  have hrx : r < M.length - 1 := par_lt M 2 _ r hr
  have hlen2 : 2 ≤ M.length := by omega
  have D := C.drop hlen2
  have hGall := good3_expand_t2V3 hM hS IW D hz h2 (t2BelowXE_V3U hB hM hS IW D hz h2)
    (t2CopyResV3 hM hS IW hz h2)
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  obtain ⟨L, hL⟩ : ∃ L, M.length - 1 = r + L := ⟨M.length - 1 - r, by omega⟩
  have hlen : r + L + 1 = M.length := by omega
  rw [hL] at hr
  have hexp : ∀ m, expand M m = TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m := by
    intro m
    have h := expand_eq_gexp M m hlen2 hzT (by rw [h2]; rw [hL]; exact hr)
    rw [h2, hL] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  have hCN := IN.cons
  have hGN := IN.good
  have key := t2_monoV3U hB hM hS IW D hz h2 hlen hr n hn
    (fun m hm1 _ τ hτ => by rw [← hexp m] at hτ ⊢; exact hGall m hm1 τ hτ) σ
    (by rw [← hexp n]; exact hCN)
    (fun j _ hj => by rw [← hexp n] at hj; exact ⟨hGN.ot_o j hj, hGN.ot_v j hj⟩)
    (by rw [← hexp n]; exact hGN)
  exact key i (by omega)

/-- **`StepMonoSibV3` at the steps of type `t = 0` and `t = 1`.** -/
def StepMonoSib01 : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → col M (M.length - 1) ≠ (0, 0, 0) → TRIO.srow M (M.length - 1) ≠ 2 →
    ∀ n, 2 ≤ n → ∀ σ rkN, Inv3V3 (expand M n) σ rkN → ∀ p u w, u ∈ children (expand M n) p →
      w ∈ children (expand M n) p → u < w → (∀ e ∈ children (expand M n) p, u < e → w ≤ e) →
      col (expand M n) u = col (expand M n) w → col (expand M n) u ≠ bump (expand M n) p →
      ¬ (Counted (expand M n) p u ∧ Counted (expand M n) p w) →
      (∃ j ∈ children (expand M n) w, col (expand M n) j = bump (expand M n) w ∧
        children (expand M n) j ≠ []) →
      ¬ (upg (expand M n) (w - 1) = some w ∧ topped (expand M n) u = true) →
      w < M.length - 1 → σ.v w ≤ ρ.v w

/-- `StepMonoSibV3` from its part at `t = 0, 1`; the part at `t = 2` is `stepMonoV3_t2`. -/
theorem stepMonoSibV3_of_01 (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (h01 : StepMonoSib01) :
    StepMonoSibV3 := by
  intro M ρ rk C hz n hn σ rkN IN p u w hu hw huw hnext hcol hb hc hnon hA hwx
  by_cases h2 : TRIO.srow M (M.length - 1) = 2
  · exact stepMonoV3_t2 hBXU2 M ρ rk C hz h2 n hn σ rkN IN w hwx
  · exact h01 M ρ rk C hz h2 n hn σ rkN IN p u w hu hw huw hnext hcol hb hc hnon hA hwx

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP in
/-- **`HSibColV3` from the other order residuals, step monotonicity at the pairs for `t = 0, 1`, and the copy
pairs.** -/
theorem hSibColV3_of_route2 (h01 : StepMonoSib01) (hCopyU : SibCopyU4) : HSibColV3 :=
  hSibColV3_of_route hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
    (stepMonoSibV3_of_01 hBXU2 h01) hCopyU

end

#print axioms t2_monoV3U
#print axioms stepMonoV3_t2
#print axioms hSibColV3_of_route2

end Ytosk.ASib
