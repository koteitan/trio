import Inverse.VaultSeedDom

/-! # Low grandchildren followed by a high leaf need no sibling hypothesis -/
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

theorem low_inside (h : Ready M ρ rk i) (hs : standard M) (ht : Anc0 M q (k+1))
    (hm : rk false m < rk true i) (hq : q ∈ children M m)
    (hb : d ∈ children M q) (he : col M d = bump M q) (hc : k ∈ children M d)
    (hr : rk false k < rk true i) (hl : entry M 1 k < entry M 1 q) : ρ.v k ≤ ρ.v m := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  have I := X.toSInv
  have hk := (mem_children hc).2
  have hdk := (mem_children_iff.mp hc).2
  have hqd := (mem_children_iff.mp hb).2
  have hmq := (mem_children_iff.mp hq).2
  have hd := bump_e1 he
  have h₂ : entry M 2 k = 0 := by
    by_contra hne
    have := J _ _ hne hdk
    omega
  by_cases hz : entry M 1 k = 0
  · rw [(h.cons _ hk).2,vRhs,if_pos hz];exact z_le _
  have hle := X.r1s _ _ hmq
  have hmd := (anc0_of_child hq).trans (anc0_of_child hb)
  have hmk := hmd.trans (anc0_of_child hc)
  have above (g) (ha : Anc0 M g k) (hneq : g ≠ k) (hl' : entry M 1 g ≤ entry M 1 k) : Anc0 M g m :=
    anc0_par (anc0_par (anc0_par ha hneq hdk)
      (by intro h;subst g;omega) hqd) (by intro h;subst g;omega) hmq
  cases hu : upg M k with
  | none =>
    obtain ⟨g,hg⟩ := par1_exists I.e00 I.r01 (Nat.pos_of_ne_zero hz)
    obtain ⟨ha,hgk,h₁,_⟩ := par1_facts hg
    have hgm := above g ha hgk.ne h₁.le
    have hw := (le1_window hk ha).mp (le1_par1_up
      ⟨by omega,by omega,.refl⟩ hg hk)
    have hguard := (le1_window (hmk.le.trans_lt hk) hgm).mpr
      (fun t ht' ha' hc' => hw t ht' (ha'.trans hmk) hc')
    have hlt := strict_guard h hguard (by intro he;subst g;omega) hm
    have hot := opt h hk hr
    rw [(h.cons _ hk).2,vRhs,if_neg hz,if_pos h₂,hu]
    change sf (add (vOpt ρ (par M 1 k)) one) ≤ _
    rw [add_one_eq_succ hot,sf_ot (isOT_succ hot),hg]
    exact succ_le_of_lt hlt
  | some g =>
    obtain ⟨_,_,_,h₁,hf|⟨ha,hgk⟩⟩ := upg_facts hu
    · subst g
      obtain ⟨b,hp',hj',_⟩ := upg_facts hu
      have hlt := par1_entry_lt hp'
      have hbm := above b (anc0_of_par M 1 _ _ hp') (par_lt _ _ _ _ hp').ne hlt.le
      have hqb := anc0_par ht (by have := (mem_children hb).1;have := (mem_children hc).1;omega) hj'
      exact ((mem_children hq).1.not_ge (hqb.trans hbm).le).elim
    rw [upgraded h hk hr hz h₂ hu]
    exact (spine I.r0p I.z2 I.uab I.bumpE2 J h hk hu ha hgk m
      (above g ha hgk.ne h₁.le) hmk (hmd.le.trans_lt (mem_children hc).1).ne).2 hm

#print axioms low_inside
end Walk
end Ytosk.Inverse.Extension

