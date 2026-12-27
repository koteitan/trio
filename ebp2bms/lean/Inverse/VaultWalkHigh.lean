import Inverse.VaultWalkLow

/-! # A high leaf passes only zero components or refers to the next branch -/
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

theorem high (h : Ready M ρ rk i) (X : SInvX M) (hq : q ∈ children M m)
    (h₁ : entry M 1 m < entry M 1 q)
    (hb : d ∈ children M q) (he : col M d = bump M q) (hc : k ∈ children M d)
    (hr : rk false k < rk true i) (hl : entry M 1 q ≤ entry M 1 k)
    (ih : ∀ n, n ∈ children M m → entry M 1 m < entry M 1 n → entry M 2 n = 1 →
      rk false n < rk false k → Narrow (ρ.v m) (ρ.v n)) : Narrow (ρ.v m) (ρ.o k) := by
  have I := X.toSInv
  have hk := (mem_children hc).2
  obtain ⟨h₂,hn,_⟩ := X.loc.2.2.2 q d k hb he hc hl
  have heq := le_antisymm (I.z1c _ _ (e2_of_col he) hc) ((bump_e1 he).le.trans hl)
  have hp := par1_same_of_eq hk (mem_children_iff.mp hc).2 heq
    (t_bump_par1 hb he (par1_of_child (mem_children_iff.mp hq).2 h₁))
  have h₃ : entry M 1 k ≠ 0 := by omega
  have hh := h.higher _ _ _ le_rfl hr hk h₃ hp
  rw [o_nochild h.cons hk hn (h.sub _ hk hr)]
  refine .inr ⟨_,hh,rfl,?_⟩
  intro a ha x hx
  cases hu : upg M k with
  | none =>
    have ho := opt h hk hr
    rw [(h.cons _ hk).2,vRhs,if_neg h₃,if_pos h₂,hu] at hx
    change x ∈ comps a (sf (add (vOpt ρ (par M 1 k)) one)) at hx
    rw [sf_ot (isOT_add ho isOT_one)] at hx
    rcases comps_add _ _ _ _ hx with hx|hx
    · rw [comps_nil_of_le ho (by rw [hp];exact ha.le)] at hx
      contradiction
    exact comps_one_eq hx
  | some n =>
    obtain ⟨m',hp',hn',he',hf⟩ := upg_facts hu
    rw [hp] at hp';cases hp'
    have hnq := (mem_children_iff.mp hq).2
    have hnr := ((h.rank _ hk).2.2 h₃).2.1 h₂ n hu
    have hm := upg_lt hk hu
    obtain ⟨_,_,_,hcol,_⟩ := upg_spec hu
    have h₂' : entry M 2 n = 1 := by have := e2_of_col hcol;have := I.z2 n;omega
    rcases hf with hf|⟨ha',hlt⟩
    · rw [upgraded h hk hr h₃ h₂ hu] at hx
      exact narrow_comps (h.sub _ hm (hnr.trans hr))
        (ih n (mem_children_iff.mpr ⟨hm,hn'⟩) (by omega) h₂' hnr) ha hx
    have hnd := anc0_par ha' hlt.ne (mem_children_iff.mp hc).2
    have hnd' : n ≠ d := by
      intro h;subst n;rw [(mem_children_iff.mp hb).2] at hn'
      have := (mem_children hq).1;cases hn';omega
    have hnq' := anc0_par hnd hnd' (mem_children_iff.mp hb).2
    have hne : n = q := by
      by_contra h
      have := (anc0_par hnq' h hnq).le
      have := par_lt _ _ _ _ hn'
      omega
    subst n
    exact (I.uab _ _ hu (by omega) d hb he (anc0_of_child hc)).elim

#print axioms high
end Walk
end Ytosk.Inverse.Extension

