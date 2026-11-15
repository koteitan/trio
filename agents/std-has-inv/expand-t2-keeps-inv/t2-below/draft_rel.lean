/-
**t2-below, the seed part: the facts at the seed from one relation of the arguments (2026-11-15).**

Write `o_M(r) = ψ_V(X)` and `o_N(r) = ψ_V(X′)` (`V = v_M(r) = v_N(r)`).  `SeedRel` asks: `X′ < X`, `X′` is standard,
every summand of `X` and of `X′` is at least `Ω_{V+1}`, `REr X X′`, and `RelR V X′ X` (Buchholz's `◁` at the levels
`≤ V`, where a component below `X′` is exempt and the components of `V` also dominate).  From it:
- `RClaimU U ρ σ r` for every `U`: `H V X = X` and `H V X′ = X′` (`H_of_high`), and `RelR` gives `RelRU`; a component
  dominated by a component `d` of `V` is handled by the premise of `RClaimU` (`d ≤ Ω_V < X′`, `d < X′`, or `d` is
  dominated by a component of `q`);
- `o_N(r) ◁ o_M(r)`: `RelR V X′ X` gives `PRelA V X′ X` (`lhdE_psi_of_prelA`);
- `o_N(r)` is standard: Buchholz's Lemma 3.4 (`closed_of_relR`).
`T2BelowSeedAtE` is the seed residual in this form; `t2Below_of_seedE_abs` is the entry.
-/
import Ytosk.V3ABlwRw

namespace Ytosk.ABlw
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- Every summand of `X` is at least `Ω_{V+1}`. -/
def HiAt (V X : T) : Prop := ∀ q ∈ summands X, ¬ q < psi (succ V) z z

/-- **The relation of the arguments of `o_M(r)` and `o_N(r)`.** -/
def SeedRel (ρ σ : Valn) (r : Nat) : Prop :=
  ∃ X X', ρ.o r = psi (ρ.v r) X z ∧ σ.o r = psi (ρ.v r) X' z ∧ X' < X ∧ isOT X' = true ∧
    HiAt (ρ.v r) X ∧ HiAt (ρ.v r) X' ∧ REr X X' ∧ RelR (ρ.v r) X' X

/-- A nonzero term whose summands are at least `Ω_{V+1}` is above `Ω_V`. -/
theorem omega_lt_of_hi {V X : T} (hX : X ≠ z) (hhi : HiAt V X) : psi V z z < X := by
  cases X with
  | z => exact absurd rfl hX
  | psi a b c =>
    have h1 : psi V z z < psi (succ V) z z := psi_lt_psi_z_iff.mpr (Or.inl (lt_succ_self V))
    have h2 : psi (succ V) z z ≤ psi a b z := not_lt.mp (hhi _ (by simp [summands]))
    exact lt_of_lt_of_le h1 (le_trans h2 (head_le_self (psi a b c)))

/-- **The seed facts from `SeedRel`.** -/
theorem seedFactsD_of_rel {M N : Mat} {ρ σ : Valn} {r L : Nat}
    (hVot : isOT (ρ.v r) = true) (hoM : isOT (ρ.o r) = true) (h : SeedRel ρ σ r)
    (hdec : T2CCase M r L → (cvals N σ r).Pairwise (fun a b => b ≤ a)) :
    SeedFactsD M N ρ σ r L := by
  obtain ⟨X, X', hX, hX', hlt, hXot, hhi, hhi', hre, hR⟩ := h
  have hXz : X' ≠ z := by
    obtain ⟨P, a, x, T', _, rfl, hT⟩ := hre
    exact app_ne_z_right hT
  have hΩ : psi (ρ.v r) z z < X' := omega_lt_of_hi hXz hhi'
  refine ⟨⟨fun _ U hU => ?_, fun X1 X1' h1 h1' _ => ?_⟩, ?_, ?_, hdec⟩
  · -- `RClaimU`
    intro p y y' q ho ho' hpq hprem
    rw [hX] at ho; rw [hX'] at ho'
    simp only [psi.injEq, and_true] at ho ho'
    obtain ⟨rfl, rfl⟩ := ho
    obtain ⟨_, rfl⟩ := ho'
    rw [H_of_high hVot hhi'] at hprem ⊢
    rw [H_of_high hVot hhi]
    intro u hUu hqu c hc1 hc2 g hg
    have huV : ¬ lt (ρ.v r) u = true := by
      have h1 : u ≤ q := not_lt.mp hqu
      have h2 : q ≤ ρ.v r := not_lt.mp hpq
      exact not_lt.mpr (le_trans h1 h2)
    rcases hR u huV c hc1 hc2 g hg with h | ⟨d, hd, hgd⟩
    · exact Or.inl h
    · rcases List.mem_append.mp hd with hd | hd
      · exact Or.inr ⟨d, List.mem_append_left _ hd, hgd⟩
      · rcases hprem u hUu hqu d hd with h | h | ⟨d', hd', hdd'⟩
        · exact Or.inl (lt_of_le_of_lt (le_trans hgd h) hΩ)
        · exact Or.inl (lt_of_le_of_lt hgd h)
        · exact Or.inr ⟨d', List.mem_append_right _ hd', le_trans hgd hdd'⟩
  · -- `REr`
    rw [hX] at h1; rw [hX'] at h1'
    simp only [psi.injEq, and_true, true_and] at h1 h1'
    rw [← h1, ← h1']; exact hre
  · -- `◁`
    rw [hX, hX']
    have hP : PRelA (ρ.v r) X' X := ⟨le_of_lt hlt, fun u hu C h1 h2 g hg => by
      rcases hR u hu C h1 h2 g hg with h | ⟨d, hd, hgd⟩
      · exact ⟨C, List.mem_cons_self .., le_of_lt (lt_trans h h1)⟩
      · rcases List.mem_append.mp hd with hd | hd
        · rcases List.mem_cons.mp hd with rfl | hd
          · exact ⟨C, List.mem_cons_self .., le_trans hgd (z_le C)⟩
          · exact ⟨d, List.mem_cons_of_mem _ (List.mem_append_left _ hd), hgd⟩
        · exact ⟨d, List.mem_cons_of_mem _ (List.mem_append_right _ hd), hgd⟩⟩
    rcases lhdE_psi_of_prelA hP with h | h
    · simp only [psi.injEq, and_true, true_and] at h
      exact absurd h (ne_of_lt hlt)
    · exact h
  · -- standard form
    rw [hX']
    rw [hX] at hoM
    rw [isOT_psi_iff]
    refine ⟨hVot, hXot, rfl, by simp [head, z_le], ?_⟩
    exact closed_of_relR (le_of_lt hlt) hR (isOT_psi_iff.mp hoM).2.2.2.2
      (fun d hd => by rw [comps_self_nil hVot] at hd; simp at hd)

/-- **Residual (seed part)**: `SeedRel` at `r` in every `M[n]`, and the decrease of the counted children of `r` in
the case C. -/
def T2BelowSeedAtE (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → ∀ n, 2 ≤ n →
    (∀ m, 1 ≤ m → m < n → ∀ τ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) τ → Good3 (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) τ) →
    ∀ σ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ →
    (∀ b j, r + L ≤ j → j < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n).length → isOT (valB σ b j) = true) →
    σ.v r = ρ.v r →
    SeedRel ρ σ r ∧ (T2CCase M r L → (cvals (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n) σ r).Pairwise (fun a b => b ≤ a))

theorem t2BelowSeedAtD_of_E {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (h : T2BelowSeedAtE M ρ) : T2BelowSeedAtD M ρ := by
  intro r L hlen hr n hn hlow σ hCN hOT hvr
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hrM : r < M.length := by omega
  obtain ⟨hRel, hdec⟩ := h r L hlen hr n hn hlow σ hCN hOT hvr
  exact seedFactsD_of_rel (C.I.good.ot_v r hrM) (C.I.good.ot_o r hrM) hRel hdec

/-- **The input `hBXU2` of `translation_order_res30`** from `SeedRel` (with the decrease in the case C) and the
absorption part. -/
theorem t2Below_of_seedE_abs (hS : T2AtV3 (fun M ρ => T2BelowSeedAtE M ρ))
    (hA : T2AtV3 (fun M ρ => T2BelowAbsAt M ρ)) : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ) :=
  t2Below_of_seedD_abs (fun M ρ rk C hz h2 => t2BelowSeedAtD_of_E C (hS M ρ rk C hz h2)) hA

end Ytosk.ABlw

#print axioms Ytosk.ABlw.seedFactsD_of_rel
#print axioms Ytosk.ABlw.t2Below_of_seedE_abs
