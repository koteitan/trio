import Inverse.VaultSeedTail

/-! # The route passes through any fixed accumulator above the original child -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Indirect
open Extension Extension.Walk V3Main.SeedPF ACpF

variable {V G X Y B D : T}

theorem Tail.up (h : Tail V G D X Y) (hv : isOT V = true) (hg : isOT G = true)
    (hl : ¬ V < lev (omega G)) (hs : D ≤ s) (hvs : V < s)
    (hfs : shf V (level V G) s = s)
    (hb : isOT B = true) (hf : sh V (level V G) B = B)
    (hfix : sh V (level V G) (step a B s X z) = step a B s X z)
    (ho : isOT (psi s X z) = true) (ho' : isOT (psi s Y z) = true)
    (hh : ∀ t ∈ summands B, psi s X z ≤ t)
    (hh' : ∀ t ∈ summands B, psi s Y z ≤ t) :
    Tail V G D (step a B s X z) (step a B s Y z) := by
  have hr : Y < X := (h.1.bounds hv hg hl 0).2
  have hy : z < Y := by
    have := (h.1.bounds hv hg hl 0).1
    exact (z_le _).trans_lt this
  have htr : (B < X ∧ psi a z z < psi s X z) ↔ (B < Y ∧ psi a z z < psi s Y z) := by
    constructor
    · rintro ⟨hx,hu⟩
      refine ⟨lt_of_not_ge (fun hh => h.1.no_fixed hv hg hb hf hh hx),?_⟩
      exact (le_psi_sub (le_of_trig hu)).trans_lt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hy⟩))
    rintro ⟨hy,hu⟩
    exact ⟨hy.trans hr,hu.trans (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hr⟩))⟩
  have hh₀ : (step a B s X z = X ∧ step a B s Y z = Y) ∨
      ∃ C, step a B s X z = app C (psi s X z) ∧ step a B s Y z = app C (psi s Y z) := by
    change (lt B X = true ∧ lt (psi a z z) (psi s X z) = true) ↔
      (lt B Y = true ∧ lt (psi a z z) (psi s Y z) = true) at htr
    by_cases ht : lt B X = true ∧ lt (psi a z z) (psi s X z) = true
    · rw [step,if_pos ht,step,if_pos (htr.mp ht)]
      exact h.frames hs hvs hfs ho ho'
    rw [step,if_neg ht,step,if_neg (mt htr.mpr ht),step_add hh,step_add hh']
    exact .inr ⟨B,rfl,rfl⟩
  rcases hh₀ with ⟨hm,hp⟩|⟨C,hm,hp⟩
  · rwa [hm,hp]
  rw [hm] at hfix
  rw [hm,hp]
  have he := unfurl hfix
  rw [sh_psi_gt hvs] at he
  exact h.enclose hvs (psi.inj he).1 hfix

#print axioms Tail.up

end Indirect
end Ytosk.Inverse.ThirdRow

