import Inverse.VaultWalkBranch

/-! # Every nonterminal output in the branch has at least its first subscript -/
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

variable (X : SInvX M) (hj : j ∈ children M i) (h₁ : entry M 1 i < entry M 1 j)
include hj

theorem Branch.rise (hk : Branch M i j k) : entry M 1 i < entry M 1 k :=
  hk.guard.rise ((mem_children hj).1.trans_le hk.under.le).ne'

include X h₁

theorem Branch.zero (J : RowJ M) (hk : Branch M i j k) (hn : j ≠ k)
    (he : entry M 1 k = entry M 1 j) : entry M 2 k = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_contra! h₂
    obtain ⟨m,hm,hjm⟩ : ∃ m, par M 0 k = some m ∧ Anc0 M j m := by
      cases hk.under with
      | refl => contradiction
      | step hp ha => exact ⟨_,hp,ha⟩
    have hkm := mem_children_iff.mpr ⟨hk.guard.2.2.1,hm⟩
    have hh := hk.above hj hjm (anc0_of_child hkm)
    have ht := hh.rise hj
    have := X.r1s j i (mem_children_iff.mp hj).2
    have := J k m h₂ hm
    have he' : entry M 1 m = entry M 1 j := by omega
    have hb : col M k = bump M m := by
      rw [col_eq_entries,bump,X.r0p _ _ hm,he',he,show entry M 2 k = 1 by have := X.z2 k;omega]
    by_cases h : j = m
    · subst m;exact hk.avoid k hkm hb (.refl _)
    have := ih m (mem_children hkm).1 hh h he'
    have := X.toSInv.bumpE2 m k hkm hb
    omega

theorem Branch.floor (h : Ready M ρ rk i) (J : RowJ M) (hk : Branch M i j k)
    (hr : rk false k < rk true i) (hn : ∃ d, d ∈ children M k) : ρ.v j ≤ ρ.v k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases he : j = k
    · rw [he]
    have hkm := hk.guard.2.2.1
    have hl := hk.rise hj
    have hz : entry M 1 k ≠ 0 := by omega
    have hjp := (mem_children_iff.mp hj).2
    have hjs := X.r1s j i hjp
    by_cases hh : entry M 1 j < entry M 1 k
    · obtain ⟨m,hm,_,hjm⟩ := par1_near hk.under he hh
      have hmk := anc0_of_par M 1 m k hm
      have hmk' := par_lt _ _ _ _ hm
      obtain ⟨d,hd,hd'⟩ := anc0_child hmk hmk'.ne
      have hd'' := mem_children_iff.mpr ⟨hd'.le.trans_lt hkm,hd⟩
      have hrm := (((h.rank k hkm).2.2 hz).1 m hm).trans hr
      exact (ih m hmk' (hk.above hj hjm hmk) hrm ⟨d,hd''⟩).trans
        (h.higher _ _ _ le_rfl hr hkm hz hm).le
    have heq : entry M 1 k = entry M 1 j := by omega
    have h₂ := hk.zero X hj h₁ J he heq
    have hm := par1_of_child hjp h₁
    have hm' : par M 1 k = some i := by
      obtain ⟨g,hg,hg'⟩ := le1_par1_down hk.guard.2 ((mem_children hj).1.trans_le hk.under.le).ne'
      by_cases hgi : g = i
      · rwa [hgi] at hg
      have := Guard.rise ⟨row_one hg',hg'⟩ hgi
      have := par1_entry_lt hg
      omega
    cases hu : upg M j with
    | some g =>
      obtain ⟨m,hp,_,_,hg|⟨ha,hg'⟩⟩ := upg_facts hu
      · obtain ⟨d,hd⟩ := hn
        have hjd := hk.under.trans (anc0_of_child hd)
        have hne := hk.under.le.trans_lt (mem_children hd).1
        subst g
        exact (hne.ne (leaf_of_upg_next X.r0p hu d hjd).symm).elim
      rw [hm] at hp;cases hp
      have := (anc0_par ha hg'.ne hjp).le
      obtain ⟨n,hn',hn''⟩ := upg_target_par0 X.r0p hu
      rw [hm] at hn';cases hn'
      have := par_lt _ _ _ _ hn''
      omega
    | none =>
      by_cases hj₂ : entry M 2 j = 0
      · rw [(h.cons j (mem_children hj).2).2,vRhs,if_neg (by omega : entry M 1 j ≠ 0),if_pos hj₂,hu]
        have ho : isOT (vOpt ρ (par M 1 j)) = true := by
          rw [hm];exact h.sub _ h.size (h.rank _ h.size).1
        change sf (add _ one) ≤ _
        rw [add_one_eq_succ ho,sf_ot (isOT_succ ho),hm]
        exact succ_le_of_lt (h.higher _ _ _ le_rfl hr hkm hz hm')
      obtain ⟨d,hd⟩ := hn
      have hn' := (mem_children hd).1.trans (mem_children hd).2
      have hnext := X.r0p _ _ (child_succ (anc0_of_child hd) (mem_children hd).1.ne)
      have hk0 := anc0_e0_lt hk.under he
      have hj0 := X.r0p _ _ hjp
      have hi₂ : entry M 2 i ≠ 1 := fun hi => no_par1_of_e2 X.toSInv.z1c (mem_children hj).2 hi hm
      have hc : col M j = (entry M 0 i + 1, entry M 1 k, entry M 2 i + 1) := by
        rw [col_eq_entries,hj0,heq,show entry M 2 i = 0 by have := X.z2 i;omega,
          show entry M 2 j = 1 by have := X.z2 j;omega]
      rw [upgraded h hkm hr hz h₂ (upg_of_anc_target (by have := mem_children hd;omega) hz h₂
        hm' hm hc hk.under he (by omega))]

#print axioms Branch.floor
end Walk
end Ytosk.Inverse.Extension

