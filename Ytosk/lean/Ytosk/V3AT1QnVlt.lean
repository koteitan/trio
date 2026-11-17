/-
**t = 1, q ≠ r: the field `vlt` (agent T1, 2026-11-16).**

At a bad call `i` (`P₀(i) = P₁(i) = m`, `i` the last counted child of `m`, no counted child of `i`, `W_i = A = o(r)`,
a summand `q` of `V_i = v(m)` in the window `A[seed] ≤ q < A`), `V_i < A`.

`bad_vlt_seed`: the step frame fact `TPLoSX` is applied at the column `m`. `o(i) = Ω_{v(i)}` and `i` is the last
counted child of `m`, so `o(m) = ψ_{v(m)}(B + Ω_{v(i)})`: the argument has no part below `Ω_{v(m)+1}` (`v(m) < v(i)`)
and ends with `Ω_a`, `a = v(i) = V_i + A`. The first alternative of `tplosx` says `a[seed] > v(m)`. With
`v(m) = P + X`, `X < A`, `v(i) = P + A`: `a[seed] = P + A[seed]`, and the window summand `q` lies in `X`, so
`A[seed] ≤ q ≤ X` and `a[seed] ≤ v(m)`. So the second alternative holds: `a` is the bump term `A`, that is
`V_i + A = A`, and `V_i < A`.

- `hQN_of_res7`: `HQNInputsV3` from `HFrameV3` and `HQNRes7V3` (`upgR`, and with a bad call at the seed the three
  fields `window`, `rest`, `carry`).
- `hQN_of_keep7`, `hQN_of_eq7`: the same with `HKeepUpg` or `HEqUpg` in place of `upgR`.
-/
import Ytosk.V3AT1QnKeep

namespace Ytosk.AT1
open T Ytosk Ytosk.WfQnE2 Ytosk.WfQnE3 Ytosk.WfBad Ytosk.V3Main Ytosk.WfExQ1 Ytosk.WfExQ2

/-- The hole level of `ψ_a(X)` is that of `X`. -/
theorem holeLev_arg' {a X : T} (hX : X ≠ z) : holeLev (psi a X z) = holeLev X := by
  cases hc : cof X with
  | big μ => simp [holeLev, hX, hc, holeLev_cof hc]
  | zero => simp [holeLev, hX, hc]
  | succ => simp [holeLev, hX, hc]
  | omega => simp [holeLev, hX, hc]

/-- **At a bad call at the seed, `V_i < A`.** -/
theorem bad_vlt_seed (hF : HFrameV3) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z) {i : Nat}
    (hB : BadSet M (r + L) ρ r ((drop1 M (r + L) rk).o r) i) :
    vOpt ρ (par M 1 i) < ρ.o r := by
  have I := C.I
  have hlast : M.length - 1 = r + L := by omega
  obtain ⟨hHD, _, _, _, hbr⟩ := qn_setup C hlen h1 hx2 hqr hro
  obtain ⟨hi, hdi, ⟨m, Lc, hp0, hp1, hcli, hclm, _⟩, he1, he2, hW, q, hq, hqW, hqn⟩ := hB
  have hiM : i < M.length := by omega
  have hmi : m < i := par_lt M 0 i m hp0
  have hmM : m < M.length := by omega
  have hq' : q ∈ summands (ρ.v m) := by rw [hp1] at hq; exact hq
  rw [hp1]
  show ρ.v m < ρ.o r
  -- `v(i) = v(m) + A`
  have hv : ρ.v i = add (ρ.v m) (psi (ρ.v r) br z) := by
    have h := v_bump_eq I.cons I.good hiM he1 he2
    rw [hp1, hW, hro] at h
    exact h
  rw [hW, hro] at hqW hqn
  -- `o(i) = Ω_{v(i)}`
  have hoi : ρ.o i = psi (ρ.v i) z z := by
    apply o_nocnt I.cons I.good hiM
    intro d hd
    apply not_counted_iff
    intro hcnt
    have hmem : d ∈ CL M i := by
      unfold CL; exact List.mem_filter.mpr ⟨hd, by simpa using hcnt⟩
    rw [hcli] at hmem
    simp at hmem
  -- `o(m) = ψ_{v(m)}(B + Ω_{v(i)})`
  have hsing := cvals_single I.cons I.good m
  have hdec := I.good.dec m hmM
  rw [cvals_eq_map I.cons I.good m, hclm, List.map_append, List.map_cons, List.map_nil, hoi] at hsing hdec
  have hom : ρ.o m =
      psi (ρ.v m) (add (spArg (ρ.v m) z (sumN (Lc.map ρ.o))) (psi (ρ.v i) z z)) z := by
    rw [o_spArg I.cons I.good hmM, cvals_eq_map I.cons I.good m, hclm, List.map_append, List.map_cons,
      List.map_nil, hoi, sumN_append_dec hsing hdec, sumN_singleton (hsing _ (by simp)), spArg_app,
      spArg_single]
    congr 1
    unfold step
    rw [if_neg (fun h => T.not_lt_z _ h.1)]
  generalize spArg (ρ.v m) z (sumN (Lc.map ρ.o)) = Bst at hom
  -- `m` is in `D`
  have him : i ∈ children M m := mem_children_iff.mpr ⟨hiM, hp0⟩
  have hicnt : Counted M m i := by
    have hmem : i ∈ CL M m := by rw [hclm]; simp
    unfold CL at hmem
    simpa using (List.mem_filter.mp hmem).2
  have hDm : DepX M (r + L) true m := DepX.ochild him hicnt.1 hicnt.2 (DepX.ov hdi)
  -- `v(m) < v(i)`
  have hvlt : ρ.v m < ρ.v i := v_par1_lt I.cons I.good I.rank (rk false i) i m le_rfl hiM he1 hp1
  -- the argument of `o(m)` has no part below `Ω_{v(m)+1}`
  have hylo : (split (add Bst (psi (ρ.v i) z z)) (psi (succ (ρ.v m)) z z)).2 = z := by
    have hge : psi (succ (ρ.v m)) z z ≤ psi (ρ.v i) z z := by
      rcases (le_iff _ _).mp (succ_le_of_lt hvlt) with h | h
      · exact le_of_lt (psi_lt_psi_z_iff.mpr (Or.inl h))
      · rw [h]
    have hall : ∀ t ∈ summands (add Bst (psi (ρ.v i) z z)), ¬ t < psi (succ (ρ.v m)) z z := by
      intro t ht hlt
      rcases summands_add_single Bst t ht with h | ⟨_, h⟩
      · rw [h] at hlt; exact absurd hlt (not_lt.mpr hge)
      · exact h (lt_of_lt_of_le hlt hge)
    have h := split_app_of (B := add Bst (psi (ρ.v i) z z)) (X := z) hall (Or.inl rfl)
    rw [app_z_right] at h
    rw [h]
  have hyz : add Bst (psi (ρ.v i) z z) ≠ z := add_single_ne_z _ _ _
  have hla : last (add Bst (psi (ρ.v i) z z)) = psi (ρ.v i) z z := last_add_single _ _ _
  have hns : isSucc (ρ.v i) = false := by
    have hl : last (ρ.v i) = psi (ρ.v r) br z := by rw [hv]; exact last_add_single _ _ _
    unfold isSucc
    rw [hl]
    simp [one, hbr]
  have hO : OHole (ρ.v i) := ohole_of_holeT (hHD.hole false i hdi hi)
  have hl : holeLev (add Bst (psi (ρ.v i) z z)) = ρ.v r := by
    have h : holeLev (ρ.o m) = ρ.v r := holeLev_holeT (hHD.hole true m hDm (by omega))
    rw [hom, holeLev_arg' hyz] at h
    exact h
  have hT := (hF M ρ rk C.std C.ne C.nonempty C.I C.pre).2.1 r (ρ.v r) br (by rw [hlast]; exact h1) (by rw [hlast]; exact hqr)
    (by rw [hlast]; exact hx2) hro m (by omega) (by rw [hlast]; exact hDm) (ρ.v m) _ hom hylo (ρ.v i) hla hns
    hO hl
  rcases hT with hfirst | ⟨i', m', _, _, _, _, _, ha, hW', _⟩
  · exfalso
    apply hfirst
    rw [hlast]
    obtain ⟨B, X, hBX, _, hadd⟩ := add_prefix (ρ.v r) br (ρ.v m)
    have hfs : fsD (ρ.v i) ((drop1 M (r + L) rk).o r) =
        app B (fsD (psi (ρ.v r) br z) ((drop1 M (r + L) rk).o r)) := by
      rw [hv, hadd, fsD_app B (by simp)]
    have hXot : isOT X = true := by
      have h := I.good.ot_v m hmM
      rw [hBX] at h
      exact isOT_app_right h
    have hqX : q ∈ summands X := by
      rw [hBX, summands_app] at hq'
      rcases List.mem_append.mp hq' with h | h
      · exfalso
        have hmem : q ∈ summands (add (ρ.v m) (psi (ρ.v r) br z)) := by
          rw [hadd, summands_app]; exact List.mem_append_left _ h
        rcases summands_add_single (ρ.v m) q hmem with h2 | ⟨_, h2⟩
        · rw [h2] at hqW; exact lt_irrefl' _ hqW
        · exact h2 hqW
      · exact h
    have hle : fsD (psi (ρ.v r) br z) ((drop1 M (r + L) rk).o r) ≤ X :=
      le_trans (not_lt.mp hqn) (le_trans (summands_le_head hXot q hqX) (head_le_self X))
    have hle2 : fsD (ρ.v i) ((drop1 M (r + L) rk).o r) ≤ ρ.v m := by
      rw [hfs]
      have h := app_le_app_left B hle
      rw [← hBX] at h
      exact h
    exact psi_lt_psi_z_iff.mpr (Or.inl (lt_succ_iff.mpr hle2))
  · have hvA : ρ.v i = psi (ρ.v r) br z := by rw [ha, hW', hro]
    rw [hv] at hvA
    rw [hro]
    exact lt_of_add_absorb hvA

/-- **The field `vlt`**, at every level. -/
theorem bad_vlt (hF : HFrameV3) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z) :
    ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i →
      vOpt ρ (par M 1 i) < ρ.o r :=
  fun _ _ hB => bad_vlt_seed hF C hlen h1 hx2 hqr hro (bad_seed C hlen h1 hx2 hqr hro hB)

/-- The fields that are still asked when there is a bad call at the seed. -/
structure QnBadRes7 (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) (r L d0 : Nat) (br : T) : Prop where
  window : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i →
      ∀ q ∈ summands (vOpt ρ (par M 1 i)), ¬ q < fsD (ρ.o r) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) → q < ρ.o r →
        Lhd z q (ρ.o r)
  rest : WfQnA15.ResT1Bv M r L d0 ρ (ρ.v r) br ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)))
  carry : StepT1Carry M r L d0 ρ (ρ.v r) br ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)))

/-- The three fields at every `t = 1`, `q ≠ r` frame with a bad call at the seed. -/
def HQNBad7V3 : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → ∀ r L, r + L + 1 = M.length → 0 < L →
    par M 1 (r + L) = some r → entry M 2 (r + L) = 0 → par M 0 (r + L) ≠ some r →
      ∀ br, ρ.o r = psi (ρ.v r) br z →
        (∃ i, BadSet M (r + L) ρ r ((drop1 M (r + L) rk).o r) i) →
          QnBadRes7 M ρ rk r L (entry M 0 (r + L) - entry M 0 r) br

/-- **`HQNBadV3` from `HQNBad7V3`**: the field `vlt` is proved. -/
theorem hQNBad_of_bad7 (hF : HFrameV3) (h : HQNBad7V3) : HQNBadV3 :=
  fun M ρ rk C r L hlen hL h1 hx2 hqr br hro hex =>
    have F := h M ρ rk C r L hlen hL h1 hx2 hqr br hro hex
    ⟨bad_vlt hF C hlen h1 hx2 hqr hro, F.window, F.rest, F.carry⟩

/-- The residual bundle without `vlt`. -/
structure QnRes7V3 (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) (r L d0 : Nat) (br : T) : Prop where
  upgR : (∃ i, i < r + L ∧ DepX M (r + L) false i ∧ bumpW M ρ i = ρ.o r) → QnUpgR M ρ (r + L) r
  bad : (∃ i, BadSet M (r + L) ρ r ((drop1 M (r + L) rk).o r) i) → QnBadRes7 M ρ rk r L d0 br

/-- The residual at every actual `t = 1`, `q ≠ r` frame. -/
def HQNRes7V3 : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → ∀ r L, r + L + 1 = M.length → 0 < L →
    par M 1 (r + L) = some r → entry M 2 (r + L) = 0 → par M 0 (r + L) ≠ some r →
      ∀ br, ρ.o r = psi (ρ.v r) br z →
        QnRes7V3 M ρ rk r L (entry M 0 (r + L) - entry M 0 r) br

/-- **`HQNInputsV3` from the frame lemma and `HQNRes7V3`.** -/
theorem hQN_of_res7 (hF : HFrameV3) (h : HQNRes7V3) : HQNInputsV3 :=
  hQN_of_res6 hF fun M ρ rk C r L hlen hL h1 hx2 hqr br hro =>
    have F := h M ρ rk C r L hlen hL h1 hx2 hqr br hro
    ⟨F.upgR, fun hex =>
      have Bd := F.bad hex
      ⟨bad_vlt hF C hlen h1 hx2 hqr hro, Bd.window, Bd.rest, Bd.carry⟩⟩

/-- **`HQNInputsV3` from the frame lemma, `HKeepUpg` and `HQNBad7V3`.** -/
theorem hQN_of_keep7 (hF : HFrameV3) (hK : HKeepUpg) (hB : HQNBad7V3) : HQNInputsV3 :=
  hQN_of_keep hF hK (hQNBad_of_bad7 hF hB)

/-- **`HQNInputsV3` from the frame lemma, `HEqUpg` and `HQNBad7V3`.** -/
theorem hQN_of_eq7 (hF : HFrameV3) (hE : HEqUpg) (hB : HQNBad7V3) : HQNInputsV3 :=
  hQN_of_eq hF hE (hQNBad_of_bad7 hF hB)

#print axioms bad_vlt_seed
#print axioms bad_vlt
#print axioms hQN_of_res7
#print axioms hQN_of_keep7
#print axioms hQN_of_eq7

end Ytosk.AT1
