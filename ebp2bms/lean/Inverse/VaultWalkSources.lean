import Inverse.VaultWalkPower

/-! # Trace a hidden argument through a single call of the evaluator -/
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

variable {A : List Nat}

theorem hidden_list (hv : a ≤ v) (hs : ∀ j ∈ A, Single (ρ.o j))
    (hd : (A.map ρ.o).Pairwise (fun u t => t ≤ u))
    (hh : Hidden a s b (t2B v ρ A)) : ∃ j ∈ A, Hidden a s b (ρ.o j) := by
  induction A using List.reverseRecOn with
  | nil => exact False.elim hh
  | append_singleton L d ih =>
    obtain ⟨ho,w,y,he⟩ := hs d (by simp)
    rw [(append_step hs hd he).1] at hh
    rw [he] at ho
    rcases hidden_step ho hv hh with hh|hh
    · rw [List.map_append] at hd
      obtain ⟨j,hj,h⟩ := ih (fun _ hj => hs _ (List.mem_append_left _ hj))
        (List.pairwise_append.mp hd).1 hh
      exact ⟨j,by simp [hj],h⟩
    exact ⟨d,by simp,by rwa [he]⟩

theorem hidden_one (hc : Ceiling s b) : ¬ Hidden a s b one := by
  have hz := (z_lt_psi _ _ _).trans_le hc.whole
  simp [one,Hidden,hz.not_ge]

variable (h : Ready M ρ rk i) (hc : Ceiling s b)
include h hc

theorem hidden_index (hm : j < M.length) (hr : rk false j < rk true i)
    (hh : Hidden a s b (ρ.v j)) :
    (∃ m, par M 1 j = some m ∧ Hidden a s b (ρ.v m)) ∨
    (∃ k, upg M j = some k ∧ Hidden a s b (ρ.v k)) ∨
    (∃ d k, d ∈ children M j ∧ col M d = bump M j ∧ k ∈ children M d ∧
      Hidden a s b (ρ.o k)) := by
  have hv : Hidden a s b (vOpt ρ (par M 1 j)) →
      ∃ m, par M 1 j = some m ∧ Hidden a s b (ρ.v m) := by
    cases he : par M 1 j with
    | none => exact fun h => False.elim h
    | some m => exact fun h => ⟨m,rfl,h⟩
  by_cases h₁ : entry M 1 j = 0
  · rw [(h.cons _ hm).2,vRhs,if_pos h₁] at hh;exact False.elim hh
  by_cases h₂ : entry M 2 j = 0
  · cases hu : upg M j with
    | some k =>
      rw [upgraded h hm hr h₁ h₂ hu] at hh
      exact .inr (.inl ⟨k,rfl,hh⟩)
    | none =>
      rw [(h.cons _ hm).2,vRhs,if_neg h₁,if_pos h₂,hu] at hh
      change Hidden _ _ _ (sf (add _ one)) at hh
      rw [sf_ot (isOT_add (opt h hm hr) isOT_one)] at hh
      exact .inl (hv ((hidden_add hh).resolve_right (hidden_one hc)))
  let L := one :: (children M j).map (bumpTerm M ρ j)
  have hs (t) (ht : t ∈ L) : isOT t = true := by
    rcases List.mem_cons.mp ht with rfl|ht
    · rfl
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
    exact h.bumps hm hr h₁ h₂ d hd
  have ho := isOT_sumN L hs
  rw [(h.cons _ hm).2,vRhs,if_neg h₁,if_neg h₂,
    sf_ot (isOT_add (opt h hm hr) (isOT_omega ho))] at hh
  rcases hidden_add hh with hh|hh
  · exact .inl (hv hh)
  right;right
  obtain ⟨t,ht,he⟩ := hidden_sum hs (hidden_power hc ho hh)
  rcases List.mem_cons.mp ht with rfl|ht
  · exact (hidden_one hc he).elim
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
  rw [bumpTerm] at he
  split at he
  · rename_i hb
    have hg (u) (hu : u ∈ (children M d).map ρ.o) : isOT u = true := by
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hu
      exact h.out k (mem_children hk).2 ((((h.rank j hm).2.2 h₁).2.2 h₂ d hd hb k hk).trans hr)
    obtain ⟨u,hu,hx⟩ := hidden_sum hg (hidden_power hc (isOT_sumN _ hg) he)
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hu
    exact ⟨d,k,hd,hb,hk,hx⟩
  exact False.elim he

#print axioms hidden_index
end Walk
end Ytosk.Inverse.Extension

