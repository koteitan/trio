/-
**The absorption input of `t = 0` from the seed facts and the residual where the drop-side absorption fails
（2026-11-16、agents/…/t0-absorb）。**

`V3AT0AbsStrat.t0AbsWU_of_strat` の残り `T0OMonoR`（`o_T(e) ≤ o_N(e)`）を、単調性のエンジン
`t0_mono_eng`（V3AT0OMono）とその基 `t0_mono_base`（V3AT0OBase）で置き換えた版。
`T0BumpMono`（`W_T(i) ≤ W_N(i)`）は残りに残らない。

- `t0AbsWU_core`: `StepCtx3`・その歩の種の事実 `T0SeedsN`・「落とす側の吸収が破れる列での吸収か 2 つの形」から `T0AbsWU`。
  順位についての帰納法。bump 型の列 `i` で、落とす側の吸収が成り立つなら、`i` の bump の子の下の列 `e`（順位は `(false, i)` より低い）
  について、順位の上界つきのエンジン `t0_dep_otSU0K` から `N` の値が標準形で `M` の値以下、
  単調性のエンジンから `o_T(e) ≤ o_N(e)`、`bumpW_prefix_le` から `W_T(i) ≤ W_N(i)`、`absAt_of_drop_mono` から `AbsAt M N i`。
- `hAbsU_of_seeds_weak`: `hSeeds`・`T0AbsWeakRes` から `hAbsU`。
- `hAbsU_of_seeds_weak2`: `HDropInputsV3`・`hSeeds`・`T0AbsWeakRes2`（弱い道を前件に持つ形）から `hAbsU`。
- `hT0_of_R2`: `HDropInputsV3`・`T0SeedS2R2`・`T0SeedS3R2`・`T0AbsWeakRes2` から `hSeeds` と `hAbsU` の両方。
-/
import Ytosk.V3AT0OBase
import Ytosk.V3AT0SeedR2

namespace Ytosk.AT0

open T Ytosk Ytosk.V3Main Ytosk.WfAbsW Ytosk.WfT2X

set_option linter.unusedVariables false

/-- **`T0AbsWU` at a step** from the seed facts of the step and the absorption (or one of the two shapes) at the
columns where the drop-side absorption fails. -/
theorem t0AbsWU_core {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (hL : 0 < L) (hp : par M 0 (r + L) = some r)
    (he1 : entry M 1 (r + L) = 0)
    (hSd : ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ)
    (hW : ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ → ∀ i, i < r → entry M 1 i ≠ 0 → entry M 2 i ≠ 0 →
      ¬ AbsDropAt M (r + L) ρ (drop1 M (r + L) rk) i →
      AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ i ∨ BadAbsShape M (TRIO.gexp M r L 0 0 n) ρ σ i ∨
        UpgAbsShape M (TRIO.gexp M r L 0 0 n) ρ σ i) : T0AbsWU M r L ρ := by
  intro n hn2 σ hCN
  have hJ := (sInvXJ_std C.std C.ne).2
  have hBL := (sInvXJ_std C.std C.ne).1.loc.2.2.2
  refine ⟨?_, notBumpKidXU_struct hJ hBL⟩
  have S := C.S
  have I := C.I
  have hn : 1 ≤ n := by omega
  have hx : r + L + 1 = M.length := hlen
  have hx2 : entry M 2 (r + L) = 0 := S.r12 _ he1
  have I1 := C.pre (r + L) (by omega) (by omega)
  have IC := coreC C.S C.I
  have hDC := t0DropF2_step C hlen hL hp he1
  have K := t0NCtx2 IC hDC hlen hL hp he1 hn2 hCN
  have hdrop : ∀ k, k < r + L → PO ρ (drop1 M (r + L) rk) k ∧ PV2 M ρ (drop1 M (r + L) rk) k := by
    have h := hDC.po
    rwa [show M.length - 1 = r + L by omega] at h
  have hlN := lenN0 hlen hn (M := M) (L := L)
  have hRk1 : Rk (M.take (r + L)) rk :=
    rk_take (by omega) I.rank (hcnt_t1 hlen S.r0p S.z2 S.sibDec S.z1c S.uat)
  have hnL : L ≤ n * L := Nat.le_mul_of_pos_left L hn
  by_cases hrg : ∃ g, par M 0 r = some g
  swap
  · -- `r` is a root: nothing before `r` depends on `x`
    have hrn : par M 0 r = none := by
      cases h : par M 0 r with
      | none => rfl
      | some g => exact absurd ⟨g, h⟩ hrg
    have hm : T0BumpMono M r L := t0BumpMono_of_oMono C hlen hL hp he1
      (fun τ' hτ' n' hn' σ' hCN' e her hD => by
        exfalso
        have := nodep_G_root hlen hL hp (show 1 ≤ n' by omega) S.r0p S.z2 S.sibDec S.z1c S.uat S.uab he1 hrn
          true e hD
        omega)
    intro i hi h1 h2
    by_cases hA : AbsDropAt M (r + L) ρ (drop1 M (r + L) rk) i
    · exact Or.inl (absAt_of_drop_mono hA (hm _ I1.cons n hn2 σ hCN i hi h1 h2))
    · exact hW n hn2 σ hCN i hi h1 h2 hA
  obtain ⟨g, hg⟩ := hrg
  obtain ⟨hS1N, hS2, hS3⟩ := hSd n hn2 σ hCN g hg
  have hOTc : ∀ i, r ≤ i → i < (TRIO.gexp M r L 0 0 n).length → isOT (σ.o i) = true := by
    intro i hri hiN'
    have hph : phi0 r L i < r + L := by
      unfold phi0; rw [if_neg (by omega)]; have := Nat.mod_lt (i - r) hL; omega
    rw [(K.σB i hri hiN').1]
    unfold tauN
    simp only [if_neg (show ¬ i < r by omega)]
    split_ifs
    · exact isOT_omid hlen hL hp hn IC.r0p IC.z2 IC.sd IC.z1 IC.uat IC.uab he1 hx2 hn2 IC.cons IC.good hCN
    · exact IC.good.ot_o _ (by omega)
    · exact K.GT.ot_o _ (by rw [List.length_take]; omega)
  -- the values of the first copy
  have hvalC : ∀ e, r ≤ e → e < r + L → (drop1 M (r + L) rk).o e ≤ σ.o e := by
    intro e hre hex
    by_cases hre' : e = r
    · rw [hre']
      have h0 := K.σmid 0 (by omega)
      simp only [Nat.zero_mul, Nat.add_zero] at h0
      rw [h0]; exact K.le
    · obtain ⟨q', rfl⟩ : ∃ q', e = r + q' := ⟨e - r, by omega⟩
      have e0 : r + q' = r + (0 * L + q') := by omega
      have hσ' : σ.o (r + (0 * L + q')) = ρ.o (r + q') := by
        rw [(K.σB _ (by omega) (by rw [hlN]; omega)).1, tau_o_mid (by omega) (by omega) (by omega)]
      have hσ : σ.o (r + q') = ρ.o (r + q') := by rwa [← e0] at hσ'
      rw [hσ]
      exact (hdrop (r + q') hex).1.le
  -- the induction on the rank
  have key : ∀ K', ∀ i, i < r → rk false i ≤ K' → entry M 1 i ≠ 0 → entry M 2 i ≠ 0 →
      AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ i ∨ BadAbsShape M (TRIO.gexp M r L 0 0 n) ρ σ i ∨
        UpgAbsShape M (TRIO.gexp M r L 0 0 n) ρ σ i := by
    intro K'
    induction K' using Nat.strongRecOn with
    | _ K' ih =>
      intro i hi hK h1 h2
      by_cases hA : AbsDropAt M (r + L) ρ (drop1 M (r + L) rk) i
      swap
      · exact hW n hn2 σ hCN i hi h1 h2 hA
      left
      apply absAt_of_drop_mono hA
      have hiM : i < M.length := by omega
      obtain ⟨hRv, hRc, hRr⟩ := I.rank i hiM
      -- the engine below the rank of `(false, i)`
      have hEngF : ∀ b j, rk b j < rk false i → j < r → isOT (valB σ b j) = true ∧
          (DepX M (r + L) b j → PX M (fun i => BdXU M (TRIO.gexp M r L 0 0 n) ρ σ r i) ρ σ b j) := by
        intro b j hbj hj
        have hAbsX : ∀ i', i' < r → rk false i' ≤ rk b j → entry M 1 i' ≠ 0 → entry M 2 i' ≠ 0 →
            AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ i' ∨ BdXU M (TRIO.gexp M r L 0 0 n) ρ σ r i' := by
          intro i' hi' hrk h1' h2'
          have h := ih (rk false i') (by omega) i' hi' (le_refl _) h1' h2'
          by_cases hA' : AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ i'
          · exact Or.inl hA'
          · rcases h.resolve_left hA' with hS | hU
            · exact Or.inr (Or.inl ⟨hi', h1', h2', hA', hS⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨hi', h1', h2', hA', hU⟩))
        have := (t0_dep_otSU0K hlen hL hp hn S.r0p S.z2 S.sibDec S.z1c S.uat S.uab he1 hx2 hn2 I.cons I.good hCN hg
          I.rank (K0 := rk b j) K.C1 K.GT (fun i h1 h2 => (K.σB i h1 h2).1) (fun i h1 h2 => (K.σB i h1 h2).2)
          K.offD K.σmid K.σlast I.fc I.vs (I.vra.toLast.toP (r + L) r) I.fo I.td I.kd
          (Bd := fun i => BdXU M (TRIO.gexp M r L 0 0 n) ρ σ r i) hAbsX bdxu_up bdxu_F bdxu_cl
          (notBumpKidXU_struct hJ hBL) K.lt hS1N K.y'
          (fun hc => counted_last0 hlen hL hp he1 S.r0p S.z2 S.sibDec S.z1c S.uab S.r12 hn2 hg hc) hS3 hS2 I.ph
          (t0_shape3C2 C.std C.ne IC hDC hlen hL hp he1 g hg)
          (t0IVResC_holds M ρ rk r L C.std C.ne IC hlen hL hp he1 n hn2 g hg) b j (le_refl _) hj)
        exact ⟨this.1, this.2.1⟩
      have hEng : ∀ b j, rk b j < rk false i → j < r → isOT (valB σ b j) = true :=
        fun b j hbj hj => (hEngF b j hbj hj).1
      have hUBi : ∀ b j, rk b j < rk false i → j < r → valB σ b j ≤ valB ρ b j := by
        intro b j hbj hj
        by_cases hD : DepX M (r + L) b j
        · exact le_of_lt (PX.lt ((hEngF b j hbj hj).2 hD))
        · cases b with
          | true => show σ.o j ≤ ρ.o j; rw [(K.offD j hj).1 hD]
          | false => show σ.v j ≤ ρ.v j; rw [(K.offD j hj).2 hD]
      -- the rank of a column under a bump child of `i`
      have hrkE : ∀ j ∈ children (TRIO.gexp M r L 0 0 n) i, col (TRIO.gexp M r L 0 0 n) j =
          bump (TRIO.gexp M r L 0 0 n) i → ∀ e ∈ children (TRIO.gexp M r L 0 0 n) j, e < r →
          rk true e < rk false i := by
        intro j hj hjb e he her
        have hje := (mem_children he).1
        have hjr : j < r := by omega
        have hjM : j ∈ children M i := child_lt_r hlen hL hp hn hi hj hjr
        have heM : e ∈ children M j := child_lt_r hlen hL hp hn hjr he her
        have hjb' : col M j = bump M i := by
          rw [col_pre0 hlen hL hp hn (by omega), bump_pre0 hlen hL hp hn (by omega)] at hjb; exact hjb
        exact (hRr h1).2.2 h2 j hjM hjb' e heM
      have htake : (TRIO.gexp M r L 0 0 n).take (r + L) = M.take (r + L) := gexp_take_x hlen (by omega)
      rw [← htake]
      apply bumpW_prefix_le (show i < r + L by omega)
      · intro j hj hjx hb e he hex
        by_cases her : e < r
        · by_cases hD : DepX M (r + L) true e
          · have hrk := hrkE j hj hb e he her
            exact t0_mono_eng hlen hL hp hn S.r0p S.z2 S.sibDec S.z1c S.uat S.uab he1 hx2 hn2 I.cons I.good hCN hg
              I.rank K.C1 K.GT hRk1 hdrop K.offD hvalC hOTc (R0 := rk true e)
              (fun b' j' hj' hrk' => hEng b' j' (by omega) hj')
              (fun b' j' hj' hrk' => hUBi b' j' (by omega) hj')
              (fun hcnt _ => t0_mono_base hlen hL hp hn S.r0p S.z2 S.sibDec S.z1c S.uat S.uab he1 hx2 hn2 I.cons
                I.good hCN hg S.r12 K.C1 K.GT hRk1 hdrop K.offD K.σmid K.σlast K.le hcnt)
              true e (le_refl _) her
          · rw [(K.offD e her).1 hD]; exact (hdrop e hex).1.le
        · exact hvalC e (by omega) hex
      · intro j hj hjx hb e he hex
        exact K.GT.ot_o e (by rw [List.length_take]; omega)
      · intro j hj hb e he
        by_cases her : e < r
        · by_cases hD : DepX M (r + L) true e
          · exact hEng true e (hrkE j hj hb e he her) her
          · rw [(K.offD e her).1 hD]; exact IC.good.ot_o e (by omega)
        · exact hOTc e (by omega) (mem_children he).2
  exact fun i hi h1 h2 => key (rk false i) i hi (le_refl _) h1 h2

/-- **`hAbsU`** from `hSeeds` and the residual where the drop-side absorption fails. -/
theorem hAbsU_of_seeds_weak
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hw : T0AtV3 (fun M ρ r L => T0AbsWeakRes M ρ r L)) :
    T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ) :=
  fun M ρ rk C r L hlen hL hp he1 =>
    t0AbsWU_core C hlen hL hp he1 (hSeeds M ρ rk C r L hlen hL hp he1)
      (fun n hn σ hCN i hi h1 h2 hA =>
        hw M ρ rk C r L hlen hL hp he1 _ (C.pre (r + L) (by omega) (by omega)).cons n hn σ hCN i hi h1 h2 hA)

/-- **`hAbsU`** from the drop inputs, `hSeeds` and the residual with the weak route as premises. -/
theorem hAbsU_of_seeds_weak2 (hDI : HDropInputsV3)
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hw : T0AtV3 (fun M ρ r L => T0AbsWeakRes2 M ρ r L)) :
    T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ) :=
  fun M ρ rk C r L hlen hL hp he1 =>
    t0AbsWU_core C hlen hL hp he1 (hSeeds M ρ rk C r L hlen hL hp he1)
      (fun n hn σ hCN i hi h1 h2 hA => by
        obtain ⟨hw1, hw2, hw3⟩ := weak_of_absDrop_fail C hlen hL hp he1 (hDI M ρ rk C.std C.ne (by omega) C.I)
          hi h1 h2 hA
        exact hw M ρ rk C r L hlen hL hp he1 _ (C.pre (r + L) (by omega) (by omega)).cons n hn σ hCN i hi h1 h2
          hA hw1 hw2 hw3)

/-- **Both `t = 0` inputs `hSeeds` and `hAbsU` of `translation_order_res30`** from the drop inputs and three
residuals: the two seed residuals and the absorption residual, each with the weak route as premises. -/
theorem hT0_of_R2 (hDI : HDropInputsV3)
    (h2 : T0AtV3 (fun M ρ r L => T0SeedS2R2 M ρ r L))
    (h3 : T0AtV3 (fun M ρ r L => T0SeedS3R2 M ρ r L))
    (hw : T0AtV3 (fun M ρ r L => T0AbsWeakRes2 M ρ r L)) :
    T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ) ∧
    T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ) :=
  ⟨hSeeds_of_R2 hDI h2 h3, hAbsU_of_seeds_weak2 hDI (hSeeds_of_R2 hDI h2 h3) hw⟩

end Ytosk.AT0

#print axioms Ytosk.AT0.t0AbsWU_core
#print axioms Ytosk.AT0.hAbsU_of_seeds_weak
#print axioms Ytosk.AT0.hAbsU_of_seeds_weak2
#print axioms Ytosk.AT0.hT0_of_R2
