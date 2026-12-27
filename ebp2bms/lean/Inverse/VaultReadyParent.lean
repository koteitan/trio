import Inverse.VaultReady

/-! # Monotonicity below a parent under examination
Local forms of v_par1_lt_ot and v_find_lt, without global Good3.
-/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Ready
variable (h : Ready M ρ rk i)
include h

theorem bumps (hj : j < M.length) (hr : rk false j < rk true i)
    (h1 : entry M 1 j ≠ 0) (h2 : entry M 2 j ≠ 0)
    (c : Nat) (hc : c ∈ children M j) : isOT (bumpTerm M ρ j c) = true := by
  unfold bumpTerm
  split
  · rename_i he
    apply isOT_omega;apply isOT_sumN
    intro t ht
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
    exact h.out k (mem_children hk).2 (((h.rank _ hj).2.2 h1).2.2 h2 c hc he k hk |>.trans hr)
  rfl

theorem higher : ∀ n d m, rk false d ≤ n → rk false d < rk true i → d < M.length →
    entry M 1 d ≠ 0 → par M 1 d = some m → ρ.v m < ρ.v d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d m hn hr hi h1 hp
  have hmi := par_lt M 1 d m hp
  have hvm := h.sub m (by omega) (((h.rank d hi).2.2 h1).1 _ hp |>.trans hr)
  rw [(h.cons d hi).2]
  unfold vRhs
  rw [if_neg h1, hp]
  show ρ.v m < (if entry M 2 d = 0 then _ else _)
  split
  · rename_i h2
    cases hu : upg M d with
    | none => exact lt_sf_add_single hvm rfl ⟨z, z, rfl⟩
    | some k =>
      simp only
      obtain ⟨m', hm1, hm2, hcol, _⟩ := upg_spec hu
      rw [hp] at hm1
      cases hm1
      have hk := upg_lt_len hu
      have hkl : k < M.length := by have := upg_le hu; omega
      have he1 : entry M 1 k ≠ 0 := by rw [e1_of_col hcol]; exact h1
      have hrk := ((h.rank d hi).2.2 h1).2.1 h2 k hu
      have hvk := ih (rk false k) (by omega) k m (Nat.le_refl _) (hrk.trans hr) hkl he1 hm2
      have hkz : ρ.v k ≠ z := by
        intro h; rw [h] at hvk; exact T.not_lt_z _ hvk
      obtain ⟨s, y, hl⟩ := last_psi_form hkz
      exact lt_sf_add_single hvm (isOT_last (h.sub k hkl (hrk.trans hr))) ⟨s, y, hl⟩
  · rename_i h2
    exact lt_sf_add_single hvm
      (isOT_omega (isOT_sumN _ (by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · rfl
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht; exact h.bumps hi hr h1 h2 c hc)))
      (omega_single _)

theorem find : ∀ d, d < M.length → rk false d < rk true i → ∀ t p, t ≤ entry M 1 d →
    (ancL M d).find? (fun q => decide (entry M 1 q < t)) = some p → ρ.v p < ρ.v d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro hi hr t p ht hp
  have hpmem := List.mem_of_find?_eq_some hp
  have hpt : entry M 1 p < t := by simpa using List.find?_some hp
  have he1 : entry M 1 d ≠ 0 := by omega
  have hsome : ((ancL M d).find? (fun q => decide (entry M 1 q < entry M 1 d))).isSome := by
    rw [List.find?_isSome]; exact ⟨p, hpmem, by simp; omega⟩
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hsome
  have hpar : par M 1 d = some m := by rw [par1_find]; exact hm
  have hmi : m < d := par_lt M 1 d m hpar
  have hvm : ρ.v m < ρ.v d :=
    h.higher _ d m le_rfl hr hi he1 hpar
  have hmem := List.mem_of_find?_eq_some hm
  obtain ⟨S, hS, hSp⟩ := ancL_through (anc0_of_mem_ancL hmem) (by omega)
  -- the elements before `m` are at or above row 1 of `d`
  have hSn : ∀ s ∈ S, ¬ entry M 1 s < entry M 1 d := by
    intro s hs hlt
    rw [hS, List.find?_append] at hm
    cases hf : S.find? (fun q => decide (entry M 1 q < entry M 1 d)) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simpa using hlt) (hf s hs)
    | some s' =>
      rw [hf] at hm
      simp only [Option.some_or, Option.some.injEq] at hm
      subst hm
      have := (hSp _ (List.mem_of_find?_eq_some hf)).1
      omega
  rw [hS, List.find?_append] at hp
  have hSt : S.find? (fun q => decide (entry M 1 q < t)) = none := by
    rw [List.find?_eq_none]
    intro s hs; have := hSn s hs; simp; omega
  rw [hSt, Option.none_or, List.find?_cons] at hp
  by_cases hmt : entry M 1 m < t
  · simp only [decide_eq_true hmt] at hp
    cases hp; exact hvm
  · simp only [decide_eq_false hmt] at hp
    exact lt_trans' (ih m hmi (by omega) (((h.rank d hi).2.2 he1).1 m hpar |>.trans hr) t p (by omega) hp) hvm

theorem ancestor (h0 : par M 0 j = some i) :
    vOpt ρ (par M 1 j) ≤ ρ.v i := by
  cases he : par M 1 j with
  | none => exact z_le _
  | some m =>
    rw [par1_find,ancL_eq h0,List.find?_cons] at he
    by_cases ht : entry M 1 i < entry M 1 j
    · simp only [decide_eq_true ht] at he
      cases he;exact le_rfl
    simp only [decide_eq_false ht] at he
    exact (h.find i h.size (h.rank i h.size).1 _ m (by omega) he).le

#print axioms ancestor
end Ready
end Ytosk.Inverse.Extension
