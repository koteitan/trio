/-
**t = 2, class cnt: the term side of the base (2026-11-15, agent LbC).**

Class cnt: the last column `x` is not the bump child of `q = P_0(x)` and no column upgrades to `x`.
Then `q = r` (`t2_qn_struct`), and the argument of `o_{M[n]}(r)` satisfies the recursion of `o_r_level_qrV3`:

    Z_0 = step_V(B, V + 1, W_1),   Z_{k+1} = step_V(B, V + 1, σ(Z_k)),   σ = σ_{V, V+1},

with `B` the state of `r` before `x` (in `M`) and `W_1` from `M.take x`. The closed form `seqZ_form`
(`Z_k = B + ψ_{V+k+1}(σ^k W_1)`) needs `¬ B < W_1` (`QRRel.w1`, which depends on the open `QRNoSwitchD`).
Here only a lower bound is proved, with or without a trigger at level 0:

    `seqS_lb`     : B + Ω_{V+k+1} ≤ Z_k
    `fsD_base_lt` : fsD(ψ_V(B + Ω_{V+ω}), k) < ψ_V(Z) whenever B + Ω_{V+k+1} ≤ Z.

Measured before Lean (agents/eval-surjective/fsd-lower-bound/lb-t2/lb-t2-cnt/probe_cnt.py, field `J`).
-/
import Ytosk.V3LBT0B

namespace Ytosk.ALbC
open T Ytosk

/-- **The seed recursion from level 0** (no assumption on a trigger at level 0). -/
def seqS (V B W1 : T) : Nat → T
  | 0 => step V B (succ V) W1 z
  | k + 1 => step V B (succ V) (sh V (succ V) (seqS V B W1 k)) z

/-- If `B < W` and every summand of `W` is at least the single `c`, then `B + c ≤ W`. -/
theorem app_le_of_lt_ge {c : T} : ∀ {B W : T}, B < W → (∀ q ∈ summands W, c ≤ q) → app B c ≤ W
  | z, W, hlt, hW => by
    cases W with
    | z => exact absurd hlt (T.not_lt_z _)
    | psi a b W' =>
      have h := hW (psi a b z) (by simp [summands])
      show c ≤ psi a b W'
      exact le_trans h (head_le_self (psi a b W'))
  | psi a b B', W, hlt, hW => by
    cases W with
    | z => exact absurd hlt (T.not_lt_z _)
    | psi a' b' W' =>
      rw [app_psi]
      rw [T.psi_lt_psi] at hlt
      rcases hlt with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact le_of_lt (T.psi_lt_psi.mpr (Or.inl h))
      · exact le_of_lt (T.psi_lt_psi.mpr (Or.inr (Or.inl ⟨h1, h2⟩)))
      · subst h1; subst h2
        have ih := app_le_of_lt_ge (c := c) h3 (fun q hq => hW q (by simp [summands, hq]))
        rcases (le_iff _ _).mp ih with h | h
        · exact le_of_lt (T.psi_lt_psi.mpr (Or.inr (Or.inr ⟨rfl, rfl, h⟩)))
        · rw [h]

theorem isOT_addN {V : T} (hV : isOT V = true) (k : Nat) : isOT (addN V k) = true := by
  unfold addN
  apply isOT_app_of hV (isOT_natT k)
  intro q hq
  obtain ⟨a, y, rfl⟩ := G.mem_summands_form hq
  cases k with
  | zero => exact z_le _
  | succ k => exact one_le_of_ne_z (by simp)

/-- **The lower bound of the seed recursion**: `B + Ω_{V+k+1} ≤ Z_k`. -/
theorem seqS_lb {V B W1 s : T} (hV : isOT V = true) (hB : isOT B = true)
    (hσB : sh V (succ V) B = B) (hBc : ∀ q ∈ summands B, psi s z z ≤ q) (hks : ∀ k, addN V k < s)
    (hW1 : isOT (psi (succ V) W1 z) = true)
    (hOT : ∀ k, isOT (psi V (seqS V B W1 k) z) = true) :
    ∀ k, app B (psi (addN V (k + 1)) z z) ≤ seqS V B W1 k := by
  have hVs : isOT (succ V) = true := isOT_succ hV
  have hVlt : V < succ V := lt_succ_self V
  have hBhi : ∀ k, ∀ q ∈ summands B, psi (addN V k) z z < q := fun k q hq =>
    lt_of_lt_of_le (psi_lt_psi_z_iff.mpr (Or.inl (hks k))) (hBc q hq)
  have hTot : ∀ k, isOT (app B (psi (addN V k) z z)) = true := fun k =>
    isOT_app_of hB (WfQrL10.isOT_om (isOT_addN hV k)) (fun q hq => le_of_lt (hBhi k q hq))
  have htrig2 : ∀ Y, lt (psi V z z) (psi (succ V) Y z) = true := fun Y =>
    psi_lt_psi_z_iff.mpr (Or.inl hVlt)
  intro k
  induction k with
  | zero =>
    show app B (psi (succ V) z z) ≤ step V B (succ V) W1 z
    by_cases hlt : B < W1
    · -- a trigger at level 0
      have hstep : step V B (succ V) W1 z = H (succ V) W1 := by
        unfold step; rw [if_pos ⟨hlt, htrig2 W1⟩]
      rw [hstep]
      apply app_le_of_lt_ge (lt_of_lt_of_le hlt (le_H hW1))
      intro q hq
      exact le_trans (le_psi_arg (z_le _)) (H_summands_ge hW1 q hq)
    · -- no trigger
      have hl : B ≠ z → psi (succ V) W1 z ≤ last B := fun hBz =>
        le_of_lt (lt_of_lt_of_le (psi_lt_psi_z_iff.mpr (Or.inl (hks 1)))
          (hBc _ (last_mem_summands hBz)))
      rw [step_app_leaf hB hlt hl]
      exact app_le_app_left B (le_psi_arg (z_le _))
  | succ k ih =>
    show app B (psi (addN V (k + 1 + 1)) z z) ≤
      step V B (succ V) (sh V (succ V) (seqS V B W1 k)) z
    have hZot : isOT (seqS V B W1 k) = true := isOT_arg (hOT k)
    have hsh : sh V (succ V) (app B (psi (addN V (k + 1)) z z)) ≤ sh V (succ V) (seqS V B W1 k) :=
      sh_le_sh hV hVs (le_of_lt hVlt) (hTot (k + 1)) hZot ih
    rw [sh_app, hσB, sh_psi_addN hV (by omega), sh_z] at hsh
    have hYot : isOT (psi (succ V) (sh V (succ V) (seqS V B W1 k)) z) = true := by
      have := isOT_shTop hV hVs hVlt (hOT k) (le_refl _)
      rwa [shf_self] at this
    have hBY : B < sh V (succ V) (seqS V B W1 k) := lt_of_lt_of_le (lt_app_of (by simp)) hsh
    have hstep : step V B (succ V) (sh V (succ V) (seqS V B W1 k)) z =
        H (succ V) (sh V (succ V) (seqS V B W1 k)) := by
      unfold step; rw [if_pos ⟨hBY, htrig2 _⟩]
    rw [hstep]
    exact le_trans hsh (le_H hYot)

/-! ## `fsD` of the old value -/

theorem mulT_one_natT : ∀ n, mulT one n = natT n
  | 0 => rfl
  | n + 1 => by
    show app one (mulT one n) = psi z z (natT n)
    rw [mulT_one_natT n]; rfl

/-- `fsD(ω, k) = k`. -/
theorem fsD_w (k : Nat) : fsD (psi z one z) (natT k) = natT k := by
  have h1 : (one = z) = False := by simp [one]
  have h2 : isSucc one = true := rfl
  unfold fsD
  simp only [h1, if_false, h2, if_true]
  show mulT (psi z (init one) z) (count (natT k)) = natT k
  rw [count_natT]
  exact mulT_one_natT k

theorem natT_le_app : ∀ (j : Nat) (c : T) (k : Nat), j ≤ k → natT j ≤ app c (natT k)
  | 0, _, _, _ => z_le _
  | j + 1, z, k, h => natT_le h
  | j + 1, psi a b c, k, h => by
    show psi z z (natT j) ≤ psi a b (app c (natT k))
    by_cases ha : a = z
    · subst ha
      by_cases hb : b = z
      · subst hb
        have ih := natT_le_app j c k (by omega)
        rcases (le_iff _ _).mp ih with h' | h'
        · exact le_of_lt (T.psi_lt_psi.mpr (Or.inr (Or.inr ⟨rfl, rfl, h'⟩)))
        · rw [h']
      · apply le_of_lt
        rw [T.psi_lt_psi]
        refine Or.inr (Or.inl ⟨rfl, ?_⟩)
        cases b with
        | z => exact absurd rfl hb
        | psi _ _ _ => exact T.z_lt_psi _ _ _
    · apply le_of_lt
      rw [T.psi_lt_psi]
      left
      cases a with
      | z => exact absurd rfl ha
      | psi _ _ _ => exact T.z_lt_psi _ _ _

/-- `fsD(V + ω, k) ≤ V + k` (`add` may absorb a finite tail of `V`). -/
theorem fsD_add_w_le : ∀ (V : T) (k : Nat), fsD (add V (psi z one z)) (natT k) ≤ app V (natT k)
  | z, k => by
    show fsD (psi z one z) (natT k) ≤ natT k
    rw [fsD_w]
  | psi a b c, k => by
    rw [add_psi_psi]
    by_cases h : psi a b z < psi z one z
    · rw [if_pos h, fsD_w]
      exact natT_le_app k (psi a b c) k (le_refl _)
    · rw [if_neg h]
      have hne : add c (psi z one z) ≠ z := by
        intro h0
        have := last_add_single (s := z) (y := one) c
        rw [h0] at this
        simp [last] at this
      show fsD (app (psi a b z) (add c (psi z one z))) (natT k) ≤ app (psi a b z) (app c (natT k))
      rw [fsD_app _ hne]
      exact app_le_app_left _ (fsD_add_w_le c k)

theorem natT_lt_succ : ∀ k, natT k < natT (k + 1)
  | 0 => T.z_lt_psi _ _ _
  | k + 1 => by
    show psi z z (natT k) < psi z z (natT (k + 1))
    rw [T.psi_lt_psi]; exact Or.inr (Or.inr ⟨rfl, rfl, natT_lt_succ k⟩)

/-- **`fsD` of the old value is below the new one**: `fsD(ψ_V(B + Ω_{V+ω}), k) < ψ_V(Z)` when
`B + Ω_{V+k+1} ≤ Z`. -/
theorem fsD_base_lt {V B s Z : T} {k : Nat} (hs : s = add V (psi z one z))
    (hZ : app B (psi (addN V (k + 1)) z z) ≤ Z) :
    fsD (psi V (app B (psi s z z)) z) (natT k) < psi V Z z := by
  have hlast : last s = psi z one z := by rw [hs]; exact last_add_single V
  have hsz : s ≠ z := by
    intro h0; rw [h0] at hlast; simp [last] at hlast
  have hss : isSucc s = false := by
    unfold isSucc; rw [hlast]; rfl
  have hX : app B (psi s z z) ≠ z := by
    intro h0
    have := WfQrL12.last_app_single (s := s) (y := z) B
    rw [h0] at this; simp [last] at this
  have hXs : isSucc (app B (psi s z z)) = false := by
    unfold isSucc
    rw [WfQrL12.last_app_single]
    have : (psi s z z == one) = false := by
      rw [beq_eq_false_iff_ne]
      intro h1; unfold one at h1
      exact hsz (T.psi.inj h1).1
    exact this
  rw [fsD_psi hX hXs, fsD_app B (by simp)]
  have hfs : fsD (psi s z z) (natT k) = psi (fsD s (natT k)) z z := by
    conv => lhs; unfold fsD
    rw [if_pos rfl, if_neg hsz, if_neg (by rw [hss]; simp)]
  rw [hfs, psi_lt_psi_z_iff]
  refine Or.inr ⟨rfl, lt_of_lt_of_le (app_lt_app_left B ?_) hZ⟩
  rw [psi_lt_psi_z_iff]
  left
  rw [hs]
  exact lt_of_le_of_lt (fsD_add_w_le V k) (app_lt_app_left V (natT_lt_succ k))

end Ytosk.ALbC

#print axioms Ytosk.ALbC.seqS_lb
#print axioms Ytosk.ALbC.fsD_base_lt
