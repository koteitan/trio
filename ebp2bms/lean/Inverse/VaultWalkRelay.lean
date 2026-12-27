import Inverse.VaultWalkGrand

/-! # Pass a large component through a final high leaf -/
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

theorem relay (h : Ready M ρ rk i) (X : SInvX M) (hq : q ∈ children M i)
    (h₁ : entry M 1 i < entry M 1 q) (hd : d ∈ children M q) (he : col M d = bump M q)
    (hk : k ∈ children M d) (hl : entry M 1 q ≤ entry M 1 k) (hr : rk true k < rk false q)
    (hrq : rk false q < rk true i) (hz : z < b) (hx : Excess (ρ.v i) b (ρ.o k)) :
    upg M k = some (k+1) ∧ k+1 ∈ children M i ∧ entry M 1 i < entry M 1 (k+1) ∧
      entry M 2 (k+1) = 1 ∧ rk false (k+1) < rk false q ∧ Excess (ρ.v i) b (ρ.v (k+1)) := by
  have I := X.toSInv
  have hm := (mem_children hk).2
  have hv := (h.rank _ hm).1.trans hr
  obtain ⟨h₂,hn,_⟩ := X.loc.2.2.2 q d k hd he hk hl
  have heq := le_antisymm (I.z1c _ _ (e2_of_col he) hk) ((bump_e1 he).le.trans hl)
  have hp := par1_same_of_eq hm (mem_children_iff.mp hk).2 heq
    (t_bump_par1 hd he (par1_of_child (mem_children_iff.mp hq).2 h₁))
  have h₃ : entry M 1 k ≠ 0 := by omega
  obtain ⟨x,hx,hb⟩ := hx
  rw [o_nochild h.cons hm hn (h.sub _ hm (hv.trans hrq))] at hx
  have hg := (comps_psi_zz hx).resolve_left (fun hx => hz.not_ge (hb.trans_eq hx))
  cases hu : upg M k with
  | none =>
    have ho := opt h hm (hv.trans hrq)
    rw [(h.cons _ hm).2,vRhs,if_neg h₃,if_pos h₂,hu] at hg
    change x ∈ comps _ (sf (add (vOpt ρ (par M 1 k)) one)) at hg
    rw [sf_ot (isOT_add ho isOT_one)] at hg
    rcases comps_add _ _ _ _ hg with hg|hg
    · rw [comps_nil_of_le ho (by rw [hp];exact le_rfl)] at hg;contradiction
    exact (hz.not_ge (hb.trans_eq (comps_one_eq hg))).elim
  | some n =>
    obtain ⟨m,hp',hn',he',hf⟩ := upg_facts hu
    rw [hp] at hp';cases hp'
    have hrn := (((h.rank _ hm).2.2 h₃).2.1 h₂ n hu).trans hv
    obtain ⟨_,_,_,hcol,_⟩ := upg_spec hu
    have h₂' : entry M 2 n = 1 := by have := e2_of_col hcol;have := I.z2 n;omega
    rcases hf with hf|⟨ha',hlt⟩
    · rw [upgraded h hm (hv.trans hrq) h₃ h₂ hu] at hg
      subst n
      exact ⟨rfl,mem_children_iff.mpr ⟨upg_lt hm hu,hn'⟩,by omega,h₂',hrn,_,hg,hb⟩
    have hnd := anc0_par ha' hlt.ne (mem_children_iff.mp hk).2
    have hnd' : n ≠ d := by
      intro h;subst n;rw [(mem_children_iff.mp hd).2] at hn'
      have := (mem_children hq).1;cases hn';omega
    have hnq := anc0_par hnd hnd' (mem_children_iff.mp hd).2
    have := (anc0_par hnq (by intro he;subst n;omega) (mem_children_iff.mp hq).2).le
    have := par_lt _ _ _ _ hn'
    omega

#print axioms relay
end Walk
end Ytosk.Inverse.Extension

