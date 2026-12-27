import Inverse.VaultWalkReview
import Ytosk.V3T0Sh3

/-! # The subscript of a child pointing to an ancestor cannot exceed the parent's
Local form of Ytosk.upg_anc_spine with the rank bound propagated only along
row-one dependencies. No global assumption on the long matrix is used.
-/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open V3Main.SeedPF ACpF
namespace Walk
variable {f f' : ColCall} {u' : T}

theorem spine_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hR0 : R0P M) (hZ2 : Z2 M) (hBE : BumpE2 M) (hJ : RowJ M)
    {i : Nat} (h : Ready M ρ rk i)
    {r k : Nat} (hrM : r < M.length) {m : Nat}
    (hm1 : par M 1 r = some m) (hmk : par M 1 k = some m)
    (hcol : col M k = (entry M 0 m + 1, entry M 1 r, entry M 2 m + 1))
    (hUAB : ∀ y ∈ children M k, col M y = bump M k → ¬ Anc0 M y r) :
    ∀ y, Anc0 M k y → Anc0 M y r → y ≠ r →
      (y ≠ k → entry M 1 y = entry M 1 k → entry M 2 y = 1 → False) ∧ (rk false y < rk true i → ρ.v k ≤ ρ.v y) := by
  have hpf := t0s_par1_facts hm1
  have hpk := t0s_par1_facts hmk
  have hek1 : entry M 1 k = entry M 1 r := e1_of_col hcol
  have hek0 : entry M 0 k = entry M 0 m + 1 := e0_of_col hcol
  have hek2 : entry M 2 k = entry M 2 m + 1 := e2_of_col hcol
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
  intro hky hyr hyr'
  by_cases hyk : y = k
  · subst hyk; exact ⟨fun h => absurd rfl h, fun _ => le_refl _⟩
  have hkyl : k < y := lt_of_le_of_ne hky.le (Ne.symm hyk)
  have hyrl : y < r := lt_of_le_of_ne hyr.le hyr'
  have hmy : Anc0 M m y := Anc0.trans hpk.1 hky
  have hym : y ≠ m := by have := hpk.2.1; omega
  have he1y : entry M 1 r ≤ entry M 1 y := hpf.2.2.2 y hmy hyr hym hyr'
  rcases Nat.lt_or_ge (entry M 1 k) (entry M 1 y) with hlt | hge
  · -- a larger row 1: through `P_1`
    obtain ⟨m', hm', hkm', hAkm'⟩ := par1_near hky (Ne.symm hyk) hlt
    have hm'y := t0s_par1_facts hm'
    have hm'r : Anc0 M m' r := Anc0.trans hm'y.1 hyr
    have hIH := (ih m' hm'y.2.1 hAkm' hm'r (by have := hm'y.2.1; omega)).2
    refine ⟨fun _ h => by omega,fun hh => ?_⟩
    have hj : y < M.length := by omega
    have hy1 : entry M 1 y ≠ 0 := by omega
    have he := ((h.rank _ hj).2.2 hy1).1 m' hm'
    exact (hIH (he.trans hh)).trans (h.higher _ _ _ le_rfl hh hj hy1 hm').le
  · have heq : entry M 1 y = entry M 1 k := by omega
    have h2y := hZ2 y
    rcases Nat.lt_or_ge (entry M 2 y) 1 with h20 | h21
    · -- row 2 is `0`: `upg(y) = k`
      have h20 : entry M 2 y = 0 := by omega
      have hy1 : entry M 1 y ≠ 0 := by have := hpf.2.2.1; omega
      have hm1y : par M 1 y = some m := by
        rw [par1_some_iff]
        refine ⟨mem_ancL_of_anc hmy (Ne.symm hym), by have := hpf.2.2.1; omega, fun w hw hmw => ?_⟩
        have hwy := anc0_of_mem_ancL hw
        have hwyl := mem_ancL_lt hw
        have := hpf.2.2.2 w (anc_between hmy w (le_of_lt hmw) (le_of_lt hwyl)) (Anc0.trans hwy hyr)
          (by omega) (by omega)
        omega
      have hy0 : entry M 0 (y + 1) = entry M 0 y + 1 := hR0 _ _ (child_succ hyr hyr')
      have hky0 := anc0_e0_lt hky (Ne.symm hyk)
      have hu' : upg M y = some k :=
        upg_of_anc_target (by omega) hy1 h20 hm1y hmk (by rw [hcol, heq, hek1]) hky (Ne.symm hyk)
          (by omega)
      refine ⟨fun _ _ h => by omega, fun hh => ?_⟩
      rw [upgraded h (by omega) hh hy1 h20 hu']
    · -- row 2 is `1`: `y` is the bump child of its parent, back to `k`
      exfalso
      have h21' : entry M 2 y = 1 := by omega
      obtain ⟨y', hpy, hky'⟩ : ∃ y', par M 0 y = some y' ∧ Anc0 M k y' := by
        cases hky with
        | refl => exact absurd rfl hyk
        | step hp ha => exact ⟨_, hp, ha⟩
      have hy'y : y' < y := par_lt M 0 y y' hpy
      have hy'r : Anc0 M y' r := Anc0.trans (Anc0.step hpy (Anc0.refl y')) hyr
      have hJy := hJ y y' (by omega) hpy
      have he1y' : entry M 1 r ≤ entry M 1 y' := by
        by_cases hy'k : y' = k
        · rw [hy'k, hek1]
        · exact hpf.2.2.2 y' (Anc0.trans hpk.1 hky') hy'r (by have := hky'.le; have := hpk.2.1; omega)
            (by omega)
      have hcolb : col M y = bump M y' := by
        rw [col_eq_entries, hR0 y y' hpy, h21']
        unfold bump; congr 2; omega
      have hyc : y ∈ children M y' := mem_children_iff.mpr ⟨by omega, hpy⟩
      by_cases hy'k : y' = k
      · subst hy'k
        exact hUAB y hyc hcolb hyr
      · have h2y' := hBE y' y hyc hcolb
        exact (ih y' hy'y hky' hy'r (by omega)).1 hy'k (by omega) h2y'


theorem spine {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hR0 : R0P M) (hZ2 : Z2 M) (hUAB : UAB M) (hBE : BumpE2 M) (hJ : RowJ M)
    {i : Nat} (h : Ready M ρ rk i)
    {r k : Nat} (hrM : r < M.length) (hu : upg M r = some k) (_hk : Anc0 M k r) (hkr : k < r) :
    ∀ y, Anc0 M k y → Anc0 M y r → y ≠ r →
      (y ≠ k → entry M 1 y = entry M 1 k → entry M 2 y = 1 → False) ∧ (rk false y < rk true i → ρ.v k ≤ ρ.v y) := by
  obtain ⟨m,hm1,hmk,hcol,_⟩ := upg_spec hu
  exact spine_of hR0 hZ2 hBE hJ h hrM hm1 hmk hcol (hUAB r k hu (by omega))

theorem upward (h : Ready M ρ rk i) (hs : standard M) (hj : j ∈ CL M i)
    (hv : ρ.v i < ρ.v j) (hu : upg M j = some k) : k = j+1 := by
  have I := (sInvXJ_std hs.1 hs.2).1.toSInv
  obtain ⟨_,_,_,_,he|⟨ha,hl⟩⟩ := upg_spec hu
  · exact he
  have hh := (mem_children (cl_mem_children hj)).2
  have hk := anc0_par ha hl.ne (mem_children_iff.mp (cl_mem_children hj)).2
  have hle := (spine I.r0p I.z2 I.uab I.bumpE2 (sInvXJ_std hs.1 hs.2).2 h hh hu ha hl
    i hk (anc0_of_child (cl_mem_children hj)) (mem_children (cl_mem_children hj)).1.ne).2 (h.rank _ h.size).1
  rw [upgraded h hh (h.child hj).1 (upg_e12 hu).1
    (by have := I.z2 j;have := (upg_e12 hu).2;omega) hu] at hv
  exact (hv.not_ge hle).elim

#print axioms upward
end Walk
end Ytosk.Inverse.Extension
