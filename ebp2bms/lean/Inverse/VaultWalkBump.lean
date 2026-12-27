import Inverse.VaultWalkGuard

/-! # Components of the last grandchild pass through the last bump -/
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

variable (h : Ready M ρ rk i)
include h

theorem opt (hj : j < M.length) (hr : rk false j < rk true i) :
    isOT (vOpt ρ (par M 1 j)) = true := by
  cases he : par M 1 j with
  | none => rfl
  | some m =>
    have hm := par_lt _ _ _ _ he
    have h1 : entry M 1 j ≠ 0 := by have := par1_entry_lt he;omega
    exact h.sub m (by omega) ((((h.rank j hj).2.2 h1).1 m he).trans hr)

theorem upgraded (hd : d < M.length) (hr : rk false d < rk true i)
    (h₁ : entry M 1 d ≠ 0) (h₂ : entry M 2 d = 0) (hu : upg M d = some j) :
    ρ.v d = ρ.v j := by
  refine v_upg_eq h.cons hd h₁ h₂ hu (opt h hd hr) ?_
  obtain ⟨m,_,_,he,_⟩ := upg_spec hu
  have hn : entry M 1 j ≠ 0 := by rwa [e1_of_col he]
  have hp : entry M 2 j ≠ 0 := by rw [e2_of_col he];omega
  have hl := ((h.rank d hd).2.2 h₁).2.1 h₂ j hu
  intro b hb hc k hk
  exact h.out k (mem_children hk).2
    ((((h.rank j (upg_lt hd hu)).2.2 hn).2.2 hp b hb hc k hk).trans (hl.trans hr))

theorem through_bump {J R K : List Nat}
    (hd : d < M.length) (hr : rk false d < rk true i)
    (h₁ : entry M 1 d ≠ 0) (h₂ : entry M 2 d ≠ 0)
    (hch : children M d = J ++ j :: R) (hb : col M j = bump M d)
    (hR : ∀ e ∈ R, col M e ≠ bump M d) (hk : children M j = K ++ [k])
    (hg : x ∈ comps u (ρ.o k)) : x ∈ comps u (ρ.v d) := by
  have hj : j ∈ children M d := by simp [hch]
  have ho (e) (he : e ∈ children M j) : Single (ρ.o e) := by
    have hm := (mem_children he).2
    exact ⟨h.out e hm ((((h.rank d hd).2.2 h₁).2.2 h₂ j hj hb e he).trans hr),
      o_psi_form h.cons hm⟩
  let F := bumpTerm M ρ d
  have hbt : x ∈ comps u (F j) := by
    unfold F bumpTerm
    rw [if_pos hb,hk,List.map_append,List.map_singleton]
    apply c1_comps_snoc_omega _ (ho k (by simp [hk])) hg
    intro t ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact (ho e (by simp [hk,he])).1
  have hJ : ∀ t ∈ one :: J.map F, isOT t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · rfl
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact h.bumps hd hr h₁ h₂ _ (by simp [hch,he])
  have hs : Single (F j) := by
    refine ⟨h.bumps hd hr h₁ h₂ j hj,?_⟩
    unfold F bumpTerm
    rw [if_pos hb]
    exact omega_single _
  have he : sumN (one :: (children M d).map F) = sumN ((one :: J.map F) ++ [F j]) := by
    rw [hch,List.map_append,List.map_cons,← List.cons_append, List.append_cons]
    apply sumN_append_zeros
    · intro t ht
      rcases List.mem_append.mp ht with ht|ht
      · exact hJ t ht
      rw [List.mem_singleton.mp ht];exact hs.1
    intro t ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact if_neg (hR e he)
  have hy : isOT (sumN (one :: (children M d).map F)) = true := by
    apply isOT_sumN
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · rfl
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact h.bumps hd hr h₁ h₂ _ he
  rw [(h.cons d hd).2,vRhs,if_neg h₁,if_neg h₂,sf_ot (isOT_add (opt h hd hr) (isOT_omega hy))]
  apply c1_comps_add_right
  rw [he]
  exact c1_comps_snoc_omega hJ hs hbt

#print axioms through_bump
end Walk
end Ytosk.Inverse.Extension
