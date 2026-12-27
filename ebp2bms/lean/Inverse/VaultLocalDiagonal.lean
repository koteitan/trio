import Inverse.VaultLocalEngine
import Ytosk.V3DiagBumpArgProof

/-! # The same diagonal argument at the pivot and every ancestor -/
namespace Ytosk.Inverse.Pivot
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

namespace Local
open WfQrL1 (glueQ glueQ_o_ge glueQ_v_ge glueQ_o_dep glueQ_v_dep glueQ_o_lt glueQ_v_lt)
variable {a b w μ : T}
variable (h : Case M r L d) (hn : 2 ≤ n)
include h

open V3Main.SeedPF

theorem ascend (hg : Good3 M (valuation M)) (hp : par M 0 i = some j)
    (hi : Anc0 M i r) (hd : DiagAt a b μ ((valuation M).o i)) :
    ∃ a', DiagAt a' b μ ((valuation M).o j) := by
  obtain ⟨hX,hJ⟩ := sInvXJ_std h.std.1 h.std.2
  have hc := consistent h.std.1 h.std.2
  have hu := hi.trans h.anc
  by_cases ht : Counted M j i
  · exact diag_step_counted hc hg h.len hp hu ht hd
  by_cases hb : col M i = bump M j
  · obtain ⟨rk,hr⟩ := rk_std h.std.1 h.std.2
    have hl := h.len
    have hpos := h.pos
    have hj := hi.le
    have hm : i ∈ children M j := mem_children_iff.mpr ⟨by omega,hp⟩
    obtain ⟨k,hk,hk'⟩ := child_toward hu (by omega) (by omega)
    have ht' := bump_child_children_counted hX hJ hm hb k hk
    apply diag_step_bump_last_counted hX hc hg hl hp (mem_children_iff.mp hk).2 hk' hb ht' hd
    intro he
    have hlt : i < r := hj.lt_of_ne (by
      rintro rfl
      exact badRoot_not_bump_child hX.toSInv (by omega) h.par hb)
    have hv := bump_ancestor_argument_cof_omega hX hJ hc hg hr hl h.par h.zero hi hlt hm hb
    have heq := (T.psi.inj (he.symm.trans (o_cl_eq hc hg (mem_children hm).2))).2.1
    rw [← heq,hd.node.2] at hv
    contradiction
  exact diag_step_uncounted_nonbump hX hc hg h.len hp hu ht hb hd

theorem diagonal (hg : Good3 M (valuation M)) :
    ∃ b, (valuation M).o r = psi ((valuation M).v r) b z ∧ b ≠ z ∧
      cof b = .big ((valuation M).v r) ∧
      ∀ i, Anc0 M i r → ∃ a, DiagAt a b ((valuation M).v r) ((valuation M).o i) := by
  obtain ⟨rk,hr⟩ := rk_std h.std.1 h.std.2
  obtain ⟨b,he,hb,hc⟩ := badRoot_argument_cof (sInvXJ_std h.std.1 h.std.2).1
    (consistent h.std.1 h.std.2) hg hr h.len h.par h.zero
  refine ⟨b,he,hb,hc,?_⟩
  suffices ∀ m i, r-i ≤ m → Anc0 M i r → ∃ a, DiagAt a b ((valuation M).v r) ((valuation M).o i) from
    fun i hi => this _ i le_rfl hi
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i hm hi
    rcases hi.le.eq_or_lt with rfl|hlt
    · rw [he]
      exact ⟨_,.here hb hc (lt_irrefl' _)⟩
    obtain ⟨k,hk,hk'⟩ := child_toward hi hlt.ne (by have := h.len;omega)
    have ht := (mem_children hk).1
    have := hk'.le
    obtain ⟨a,ha⟩ := ih (r-k) (by omega) k le_rfl hk'
    exact ascend h hg (mem_children_iff.mp hk).2 hk' ha

theorem advance (hg : Good3 M (valuation M))
    (he : (valuation M).o r = psi ((valuation M).v r) b z)
    (hb : b ≠ z) (hc : cof b = .big ((valuation M).v r))
    (s k : Nat) (hs : ∀ t, t < k → Check M r L (s+t)) :
    gam ((valuation M).v r) b k ≤ (valuation (expand M (s+k+2))).o r := by
  induction k with
  | zero => exact z_le _
  | succ k ih =>
    have hx := ih (fun t ht => hs t (by omega))
    have hw := (bounds h hg (hs k (by omega)) h.anc (par_lt _ _ _ _ h.par)).1
    rw [he,fsD_here hb hc] at hw
    rw [gam,show s+k.succ+2 = s+k+3 by omega]
    exact (psi_arg_le (fs_le_of_le hc hx)).trans hw

theorem band (hg : Good3 M (valuation M)) (ha : Atomic M)
    (s k : Nat) (hs : ∀ t, t ≤ k → Check M r L (s+t)) :
    Vault.Sweep.Band M k (s+k+3) := by
  obtain ⟨b,he,hb,hc,hd⟩ := diagonal h hg
  have hl := h.len
  have hp := h.pos
  have h0 := Horizontal.Local.ancestor h.std ha (by omega : r < M.length)
  obtain ⟨a,hd'⟩ := hd _ h0
  have hx := advance h hg he hb hc s k (fun t ht => hs t ht.le)
  obtain ⟨hw,hu⟩ := bounds h hg (hs k le_rfl) (h0.trans h.anc) (by omega)
  have hm : standard (expand M (s+k+3)) := by rw [h.step];exact h.standard_step _
  unfold Vault.Sweep.Band
  rw [Weak.atomic_root ha h.std.1 h.std.2,Weak.atomic_root (h.atomic ha (by omega)) hm.1 hm.2]
  exact ⟨by omega,hg.ot_o _ (by omega),hd'.cof_omega,(hd'.fs_le_fsD hx).trans hw,hu⟩

#print axioms diagonal
#print axioms advance
#print axioms band
end Local
end Ytosk.Inverse.Pivot
