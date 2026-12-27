import Inverse.VaultWalkSources

/-! # An edge leaving the row-one ancestry returns at most to the original level -/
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

theorem Guard.rise (hg : Guard M i d) (hd : d ≠ i) : entry M 1 i < entry M 1 d :=
  (le1_window hg.2.2.1 hg.1).mp hg.2 d hg.1 (.refl _) hd

theorem Guard.down (hg : Guard M i d) (hk : k ∈ children M d)
    (hh : entry M 1 i < entry M 1 k) : Guard M i k := by
  have ha := hg.1.trans (anc0_of_child hk)
  refine ⟨ha,(le1_window (mem_children hk).2 ha).mpr ?_⟩
  intro e he hek hei
  by_cases hn : e = k
  · rwa [hn]
  exact (le1_window hg.2.2.1 hg.1).mp hg.2 _ he
    (anc0_par hek hn (mem_children_iff.mp hk).2) hei

theorem exit_le (h : Ready M ρ rk i) (hs : standard M) (ht : Twins M ρ)
    (hg : Guard M i d) (hd : d ≠ i) (hc : k ∈ children M d)
    (hr : rk false k < rk true i) (hl : entry M 1 k ≤ entry M 1 i) : ρ.v k ≤ ρ.v i := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  have I := X.toSInv
  have hk := (mem_children hc).2
  have hdk := (mem_children_iff.mp hc).2
  have he := hg.rise hd
  have h₂ : entry M 2 k = 0 := by
    by_contra hne
    have := J _ _ hne hdk
    omega
  by_cases hz : entry M 1 k = 0
  · rw [(h.cons _ hk).2,vRhs,if_pos hz];exact z_le _
  have hik := hg.1.trans (anc0_of_child hc)
  have above (g) (ha : Anc0 M g k) (hneq : g ≠ k) (hl' : entry M 1 g ≤ entry M 1 k) : Anc0 M g i := by
    have hgd := anc0_par ha hneq hdk
    rcases anc0_total hgd hg.1 with hh|hh
    · exact hh
    by_cases hgi : g = i
    · rw [hgi];exact .refl _
    have := (le1_window hg.2.2.1 hg.1).mp hg.2 g hh hgd hgi
    omega
  have hi := (h.rank _ h.size).1
  cases hu : upg M k with
  | none =>
    obtain ⟨g,hg'⟩ := par1_exists I.e00 I.r01 (Nat.pos_of_ne_zero hz)
    obtain ⟨ha,hgk,h₁,_⟩ := par1_facts hg'
    have hgi := above g ha hgk.ne h₁.le
    have hw := (le1_window hk ha).mp (le1_par1_up ⟨by omega,by omega,.refl⟩ hg' hk)
    have hguard := (le1_window h.size hgi).mpr (fun t ht' ha' hc' => hw t ht' (ha'.trans hik) hc')
    have hlt := strict_guard h hguard (by intro he;subst g;omega) hi
    have hot := opt h hk hr
    rw [(h.cons _ hk).2,vRhs,if_neg hz,if_pos h₂,hu]
    change sf (add (vOpt ρ (par M 1 k)) one) ≤ _
    rw [add_one_eq_succ hot,sf_ot (isOT_succ hot),hg']
    exact succ_le_of_lt hlt
  | some g =>
    obtain ⟨_,_,_,h₁,hf|⟨ha,hgk⟩⟩ := upg_facts hu
    · subst g
      obtain ⟨u,b,ha⟩ := anchor X hu
      have hb' := e1_of_col ha.shape
      exact ha.le h X J ht hu hr hc
        (fun hh => by have := bump_e1 hh.2;omega)
        (above b ha.above ha.earlier.ne hb'.le) hg.1 hi
    rw [upgraded h hk hr hz h₂ hu]
    exact (spine I.r0p I.z2 I.uab I.bumpE2 J h hk hu ha hgk i
      (above g ha hgk.ne h₁.le) hik (hg.1.le.trans_lt (mem_children hc).1).ne).2 hi

#print axioms exit_le
end Walk
end Ytosk.Inverse.Extension

