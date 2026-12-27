import Inverse.VaultWalkReduce

/-! # A last high leaf absorbs all lower summands -/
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

def Narrow (v t : T) := lev t ≤ v ∨
  ∃ s, v < s ∧ t = psi s z z ∧ ∀ a, v < a → ∀ x ∈ comps a s, x = z

theorem omega_narrow (ht : isOT t = true) (hn : Narrow v t) : Narrow v (omega t) := by
  rcases hn with hl|⟨s,hs,rfl,hg⟩
  · exact .inl ((lev_omega_le _).trans hl)
  rw [omega_psi_zz ((z_le _).trans_lt hs).ne' ht]
  exact .inr ⟨_,hs,rfl,hg⟩

theorem add_narrow (hl : lev t ≤ v) (hn : Narrow v u) : Narrow v (add t u) := by
  rcases hn with hu|⟨s,hs,rfl,hg⟩
  · left
    rcases lev_add_cases t u with h|h <;> rwa [h]
  have he : add t (psi s z z) = psi s z z := by
    apply add_eq_right_of_head_lt
    cases t with
    | z => exact z_lt_psi _ _ _
    | psi w b c => exact psi_lt_psi_z_iff.mpr (.inl (hl.trans_lt hs))
  exact .inr ⟨s,hs,he,hg⟩

theorem narrow_comps (hot : isOT t = true) (hn : Narrow v t) (ha : v < a)
    (hx : x ∈ comps a t) : x = z := by
  rcases hn with hl|⟨s,_,rfl,hg⟩
  · rw [comps_nil_of_lt_Om hot (lt_om_iff.mpr (.inr (hl.trans_lt ha)))] at hx;contradiction
  exact (comps_psi_zz hx).elim id (hg a ha x)

theorem low_sum {l : List T} (hl : ∀ t ∈ l, isOT t = true ∧ lev t ≤ v) :
    lev (sumN l) ≤ v :=
  le_of_not_gt (not_lt_lev_sumN _ (fun t ht => ⟨(hl t ht).1,(hl t ht).2.not_gt⟩))

theorem sum_narrow {l : List Nat} {L : List T} {F : Nat → T} (hd : l.Pairwise (· < ·))
    (hL : ∀ t ∈ L, isOT t = true ∧ lev t ≤ v)
    (hh : ∀ d ∈ l, isOT (F d) = true ∧ Narrow v (F d) ∧ (v < lev (F d) → l.getLast? = some d)) :
    Narrow v (sumN (L ++ l.map F)) := by
  by_cases hl : ∀ d ∈ l, lev (F d) ≤ v
  · left
    apply low_sum
    intro t ht
    rcases List.mem_append.mp ht with ht|ht
    · exact hL _ ht
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
    exact ⟨(hh d hd).1,hl _ hd⟩
  push Not at hl
  obtain ⟨d,hm,hv⟩ := hl
  obtain ⟨P,hP⟩ := List.getLast?_eq_some_iff.mp ((hh _ hm).2.2 hv)
  have ho (t) (ht : t ∈ L ++ P.map F) : isOT t = true ∧ lev t ≤ v := by
    rcases List.mem_append.mp ht with ht|ht
    · exact hL _ ht
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
    have hh' := hh k (by simp [hP,hk])
    refine ⟨hh'.1,le_of_not_gt fun hl => ?_⟩
    have he := (hh'.2.2 hl).symm.trans ((hh _ hm).2.2 hv)
    rw [hP] at hd
    exact ((List.pairwise_append.mp hd).2.2 k hk d (by simp)).ne (Option.some.inj he)
  rw [hP,List.map_append,List.map_singleton,← List.append_assoc,sumN_snoc,
    sf_ot (isOT_add (isOT_sumN _ (fun _ ht => (ho _ ht).1)) (hh d hm).1)]
  exact add_narrow (low_sum ho) (hh _ hm).2.1

#print axioms sum_narrow
end Walk
end Ytosk.Inverse.Extension

