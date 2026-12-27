import Inverse.VaultTruncateApply

/-! # The two lower rows need no inequalities between evaluations -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Local
open V3Main.SeedPF (rpSucc)

open Truncation (Outputs)
open Vault.Sweep (Band)

theorem sandwich (h : Case M r L) (ha : Atomic M) (hr : 0 < r)
    (ht : Outputs (M.take (r+L))) (k : Nat)
    (hn : Good3 (expand M (k+3)) (valuation (expand M (k+3)))) :
    Band M (k+1) (k+3) := by
  rw [h.step] at hn
  have hw := upper h k hn (Truncation.drop h.std h.len h.good ht r)
  have he := bounds h ha hr (k+1) hn hw
  have ho : isOT (evaluate M) = true := by
    rw [Weak.atomic_root ha h.std.1 h.std.2]
    exact h.good.ot_o _ (List.length_pos_iff.mpr ha.1)
  have hl := h.len
  have hx : M.length-1 = r+L := by omega
  have hz : col M (M.length-1) ≠ (0,0,0) := by
    rw [hx]
    intro he
    have := (par0_spec _).mp h.par
    have := e0_of_col he
    omega
  obtain ⟨a,b,hp⟩ := (path h.std ha h.good hz).mpr (by simp [lastTy,hx,h.zero,h.e2])
  exact ⟨le_rfl,ho,hp.cof_omega,he⟩

#print axioms sandwich

end Local
end Ytosk.Inverse.Horizontal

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

open Truncation (Outputs)
open Vault.Sweep (Band)

theorem valid_of_outputs (ht : Outputs (expand M (m+3))) : valid M (r+L) m = true := by
  have hs : standard (expand M (m+3)) := by rw [h.step];exact h.standard_step _
  obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
  have hc := consistent hs.1 hs.2
  have hl : r+L < (expand M (m+3)).length := by
    rw [h.step,len_N h.len (by omega)]
    have := Nat.mul_pos (by omega : 0 < m+3-1) h.pos
    omega
  apply (valid_iff h).mpr
  intro i hi
  have hn := hi.trans_lt hl
  exact ⟨⟨ht i hn,o_psi_form hc hn⟩,ot_v_of_o hc hr ht _ hn⟩

theorem sandwich (ha : Atomic M) (hg : Good3 M (valuation M))
    (ht : Outputs (M.take (r+L))) (k : Nat)
    (hn : ∀ m, m ≤ k → Outputs (expand M (m+3))) : Band M k (k+3) := by
  have hi := initial_zero h hg ht
  have hh := band h hg ha 0 k (by
    intro t ht'
    apply check h hg hi
    intro i hl
    rw [zero_add]
    exact valid_of_outputs h (hn i (hl.trans ht')))
  rwa [zero_add] at hh

#print axioms sandwich
end Local
end Ytosk.Inverse.Pivot
