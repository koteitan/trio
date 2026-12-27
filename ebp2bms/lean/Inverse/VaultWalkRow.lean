import Inverse.VaultWalkRecover
import Ytosk.V3T0H10Core

/-! # The subscript comparison at a strict drop of row one -/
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

theorem strict_guard (h : Ready M ρ rk i) (hl : TRIO.le1 M d j)
    (hne : j ≠ d) (hr : rk false j < rk true i) : ρ.v d < ρ.v j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    obtain ⟨m,hm,hg⟩ := le1_par1_down hl hne
    have h₁ : entry M 1 j ≠ 0 := by have := par1_entry_lt hm;omega
    have hj := hl.2.1
    have hv := h.higher _ j m le_rfl hr hj h₁ hm
    by_cases he : m = d
    · rwa [he] at hv
    exact (ih m (par_lt _ _ _ _ hm) hg he ((((h.rank _ hj).2.2 h₁).1 m hm).trans hr)).trans hv

theorem row_two (hs : standard M) (hj : j ∈ CL M i) (he : entry M 2 j ≠ 0) :
    entry M 1 i < entry M 1 j := by
  obtain ⟨I,hJ⟩ := sInvXJ_std hs.1 hs.2
  have hp := (mem_children_iff.mp (cl_mem_children hj)).2
  have ht := hJ j i he hp
  have hc : Counted M i j := of_decide_eq_true (List.mem_filter.mp hj).2
  by_contra! hh
  apply hc.1
  rw [col_eq_entries,bump,I.r0p _ _ hp,le_antisymm hh ht,
    show entry M 2 j = 1 by have := I.z2 j;omega]

theorem row_drop (h : Ready M ρ rk i) (hs : standard M)
    (hd : d ∈ CL M i) (hj : j ∈ CL M i)
    (he : entry M 1 j < entry M 1 d) (hu : upg M j ≠ some (j+1)) :
    ρ.v j < ρ.v d := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  have I := X.toSInv
  have hpd := (mem_children_iff.mp (cl_mem_children hd)).2
  have hpj := (mem_children_iff.mp (cl_mem_children hj)).2
  have hmd := (mem_children (cl_mem_children hd)).2
  have hmj := (mem_children (cl_mem_children hj)).2
  have hd₁ : entry M 1 d ≠ 0 := by omega
  obtain ⟨m,hpm⟩ := par1_exists I.e00 I.r01 (Nat.pos_of_ne_zero hd₁)
  have hdv := h.higher _ d m le_rfl (h.child hd).1 hmd hd₁ hpm
  apply lt_of_le_of_lt _ hdv
  by_cases hz : entry M 1 j = 0
  · rw [(h.cons _ hmj).2,vRhs,if_pos hz];exact z_le _
  have h₂ : entry M 2 j = 0 := by
    by_contra hn
    have := row_two hs hj hn
    have := X.r1s d i hpd
    omega
  have hmi := anc0_par (anc0_of_par M 1 _ _ hpm) (par_lt _ _ _ _ hpm).ne hpd
  have hm := hmi.trans (anc0_of_child (cl_mem_children hj))
  have hmj' : m < j := lt_of_le_of_lt hmi.le (mem_children (cl_mem_children hj)).1
  have hmr := (((h.rank _ hmd).2.2 hd₁).1 m hpm).trans (h.child hd).1
  cases hk : upg M j with
  | none =>
    obtain ⟨g,hg⟩ := par1_exists I.e00 I.r01 (Nat.pos_of_ne_zero hz)
    have hgg := par1_entry_lt hg
    have he' := T0H10Core.par1_row_eq_succ X.r1s hpm
    have hgm : Anc0 M g m := by
      rcases anc0_total (anc0_of_par M 1 _ _ hg) hm with ht|ht
      · exact ht
      have hmg : m < g := lt_of_le_of_ne ht.le (fun h => by subst m;omega)
      have hgd := ht.le
      have hg' := (par1_facts hpm).2.2.2
      have hgi := anc0_par (anc0_of_par M 1 _ _ hg) (par_lt _ _ _ _ hg).ne hpj
      have hga := hgi.trans (anc0_of_child (cl_mem_children hd))
      have := hg' g ht hga hmg.ne' (by have := hgi.le;have := par_lt _ _ _ _ hpd;omega)
      omega
    have hgm' := (le1_window hmj (anc0_of_par M 1 _ _ hg)).mp
      (le1_par1_up ⟨by have := par_lt _ _ _ _ hg;omega,by have := par_lt _ _ _ _ hg;omega,.refl⟩ hg hmj)
    have hguard := (le1_window (by omega) hgm).mpr
      (fun t ha hb hc => hgm' t ha (hb.trans hm) hc)
    have hlt := strict_guard h hguard (by intro hh;subst m;omega) hmr
    have hot := opt h hmj (h.child hj).1
    rw [(h.cons _ hmj).2,vRhs,if_neg hz,if_pos h₂,hk]
    change sf (add (vOpt ρ (par M 1 j)) one) ≤ _
    rw [add_one_eq_succ hot,sf_ot (isOT_succ hot),hg]
    exact succ_le_of_lt hlt
  | some k =>
    obtain ⟨_,_,_,heq,he'|⟨ha,hkj⟩⟩ := upg_facts hk
    · exact (hu (by rwa [he'] at hk)).elim
    have hki := anc0_par ha hkj.ne hpj
    have hkd := hki.trans (anc0_of_child (cl_mem_children hd))
    obtain ⟨m',hm',_,hkm⟩ := par1_near hkd
      (by have := hki.le;have := par_lt _ _ _ _ hpd;omega) (by omega)
    rw [hpm] at hm';cases hm'
    rw [upgraded h hmj (h.child hj).1 hz h₂ hk]
    exact (spine I.r0p I.z2 I.uab I.bumpE2 J h hmj hk ha hkj m hkm hm hmj'.ne).2 hmr

#print axioms row_drop
end Walk
end Ytosk.Inverse.Extension
