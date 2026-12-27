import Inverse.VaultSeedLane

/-! # All nonterminal columns at this height refer to the same index -/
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

theorem Lane.sub (hf : Lane M r q d i) (hs : standard M) (hg : Good3 M (valuation M))
    (hi : entry M 2 r = 0) (hn : CL M i ≠ []) :
    (valuation M).v i = (valuation M).v d := by
  by_cases h : d = i
  · rw [h]
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  have hd := cl_mem_children hf.mem
  have hr := (mem_children_iff.mp hd).2
  have h₁ : entry M 1 r < entry M 1 d := by rw [hf.one];omega
  have h₂ := hf.branch.zero X hd h₁ J h hf.level
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ hn
  have hj' := cl_mem_children hj
  have hm := (mem_children hj').1.trans (mem_children hj').2
  have hn' := X.r0p _ _ (child_succ (anc0_of_child hj') (mem_children hj').1.ne)
  have hd' := anc0_e0_lt hf.branch.under h
  have hs' : col M d = (entry M 0 r + 1,entry M 1 i,entry M 2 r + 1) := by
    rw [col_eq_entries,X.r0p _ _ hr,hf.level,hf.two,hi]
  have hz : entry M 1 i ≠ 0 := by have := hf.rise;omega
  have := X.r0p _ _ hr
  have hu := upg_of_anc_target (by have := mem_children hj';omega) hz h₂ hf.par
    (par1_of_child hr h₁) hs' hf.branch.under h (by omega)
  exact v_upg_eq (consistent hs.1 hs.2) hm hz h₂ hu (vOpt_ot hg hm)
    (fun _ _ _ _ he => hg.ot_o _ (mem_children he).2)

theorem Lane.jump (hf : Lane M r q d i) (hs : standard M) (H : Ready M ρ rk r)
    (hq : q ∈ children M r) (hu : upg M (q-1) = some q) (he : CL M i = [])
    (hd : d < i) (hn : CL M d ≠ []) :
    upg M i = some (i+1) ∧ i+1 ∈ children M r ∧ (i+1 = q ∨ Chain M r q (i+1)) := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  obtain ⟨hi,h₂,h₁⟩ := Extension.Walk.root X.toSInv hq hu
  have hm := cl_mem_children hf.mem
  have hguard : Guard M r q := ⟨anc0_of_child hq,le1_par1_up ⟨H.size,H.size,.refl⟩ h₁ (mem_children hq).2⟩
  rcases (skip he hf.walk).cases_head with h|⟨f,hs',hp⟩
  · cases h;exact (hf.next.ne rfl).elim
  have := hf.branch.zero X hm (by rw [hf.one];omega) J hd.ne hf.level
  cases hs' with
  | bump => omega
  | @upgrade _ j hme _ _ hU =>
    obtain ⟨m,hp',hj,heq,hcase⟩ := upg_facts hU
    rw [hf.par] at hp';cases hp'
    have hjm := mem_children_iff.mpr ⟨upg_lt hme hU,hj⟩
    have hj₂ : entry M 2 j = 1 := by
      obtain ⟨_,_,_,hc,_⟩ := upg_spec hU
      have := e2_of_col hc;have := X.z2 j;omega
    have hj₁ := heq.trans (hf.level.trans hf.one)
    have hc := follow H X hi hguard h₂ hjm hj₁ hj₂ (ranked X H.rank hjm (by omega)) hp
    rcases hcase with hcase|⟨ha,hlt⟩
    · subst j; exact ⟨hU,hjm,hc⟩
    have hje : j = d := by
      by_contra h
      rcases anc0_total ha hf.branch.under with hx|hx
      · exact (mem_children hjm).1.not_ge (anc0_par hx h (mem_children_iff.mp hm).2).le
      exact (mem_children hm).1.not_ge (anc0_par hx (Ne.symm h) hj).le
    subst j
    obtain ⟨j,hj'⟩ := (hc.resolve_left hf.before.ne).first
    exact (hn (empty X.toSInv (mem_children hm).2 (hj'.forward X).2.1)).elim

#print axioms Lane.sub
#print axioms Lane.jump

end Indirect
end Ytosk.Inverse.ThirdRow

