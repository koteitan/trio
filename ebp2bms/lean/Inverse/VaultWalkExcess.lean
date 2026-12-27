import Inverse.VaultWalkRight
import Ytosk.V3AT0S2Comp

/-! # Pull a large component back through ordinal exponentiation -/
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

def Excess (a b t : T) := ∃ x ∈ comps a t, b ≤ x

theorem excess_sum {L : List T} (ho : ∀ t ∈ L, isOT t = true) (he : Excess a b (sumN L)) :
    ∃ t ∈ L, Excess a b t := by
  induction L using List.reverseRecOn with
  | nil =>
    obtain ⟨_,hx,_⟩ := he
    contradiction
  | append_singleton L t ih =>
    have hl (u) (hu : u ∈ L) := ho u (by simp [hu])
    rw [sumN_snoc,sf_ot (isOT_add (isOT_sumN _ hl) (ho t (by simp)))] at he
    obtain ⟨x,hx,hh⟩ := he
    rcases comps_add _ _ _ _ hx with hg|hg
    · obtain ⟨u,hu,he⟩ := ih hl ⟨x,hg,hh⟩
      exact ⟨u,by simp [hu],he⟩
    exact ⟨t,by simp,_,hg,hh⟩

theorem excess_omega (ho : isOT t = true) (hl : t < b) (hs : ∀ r ∈ summands b, t < r)
    (he : Excess a b (omega t)) : Excess a b t := by
  obtain ⟨x,hx,hb⟩ := he
  rcases AT0.comps_omega_le ho hx with ⟨w,y,hy,rfl⟩|hg
  · by_cases ht : t < E0
    · rw [omega_small ht] at hy
      cases hy;exact (hl.not_ge hb).elim
    cases t with
    | z => exact (ht (z_lt_psi _ _ _)).elim
    | psi s u c =>
      rw [omega_big ho ht] at hy
      cases hy
      have hv : ¬ lt w a = true := by
        intro h
        rw [omega_big ho ht] at hx
        simp [comps,h] at hx
      have hu : b ≤ u := by
        by_contra! h
        apply hb.not_gt
        have hle : (split u (psi (succ w) z z)).1 ≤ u :=
          (le_app_self _ _).trans_eq (split_app _ _)
        apply app_lt_of_lt (hle.trans_lt h)
        intro r hr
        apply (head_le_self _).trans_lt
        split
        · exact (rest_lt ho).trans (hs r hr)
        exact hs r hr
      exact ⟨u,by simp [comps,hv],hu⟩
  exact ⟨x,hg,hb⟩

#print axioms excess_omega
end Walk
end Ytosk.Inverse.Extension

