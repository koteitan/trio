import Inverse.VaultThinUpgrade

/-! # Common row-two hypotheses in the smaller interface -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Case
variable (h : Case M r L)
include h


theorem last_row : TRIO.srow M (M.length-1) = 2 := by
  have := h.len
  rw [show M.length-1=r+L by omega,TRIO.srow,← entry_eq,h.heights.2];rfl

theorem nz : col M (M.length-1) ≠ (0,0,0) := by
  have := h.len
  rw [show M.length-1=r+L by omega]
  intro he
  have := h.heights.2
  rw [e2_of_col he] at this
  contradiction

theorem gexp (n : Nat) :
    expand M n = TRIO.gexp M r L (entry M 0 (r+L) - entry M 0 r) (entry M 1 (r+L) - entry M 1 r) n :=
  h.step (Nat.add_sub_of_le (anc0_e0_lt h.anc (by have := h.pos;omega)).le).symm
    (Nat.add_sub_of_le (par1_entry_lt h.one).le).symm n

theorem one_step : expand M 1 = M.take (r+L) := by rw [h.gexp,gexp_one_gen h.len]

theorem good_all (hn : ∀ n, Good3 (expand M (n+1)) (valuation (expand M (n+1))))
    (m : Nat) (hm : 1 ≤ m) (τ : Valn)
    (hc : Cons (TRIO.gexp M r L (entry M 0 (r+L) - entry M 0 r) (entry M 1 (r+L) - entry M 1 r) m) τ) :
    Good3 (TRIO.gexp M r L (entry M 0 (r+L) - entry M 0 r) (entry M 1 (r+L) - entry M 1 r) m) τ := by
  rw [← h.gexp] at hc ⊢
  have hs := h.standard_step m
  obtain ⟨_,hr⟩ := rk_std hs.1 hs.2
  exact good3_congr (by simpa [Nat.sub_add_cancel hm] using hn (m-1))
    (agree_of_cons (consistent hs.1 hs.2) hc hr)

theorem setup (hg : Good3 M (valuation M))
    (hn : ∀ n, Good3 (expand M (n+1)) (valuation (expand M (n+1)))) :
    ∃ rk, Thin.Basic M (valuation M) rk ∧ Thin.Context M (valuation M) rk := by
  obtain ⟨rk,hr⟩ := rk_std h.std.1 h.std.2
  have hl := h.len
  refine ⟨rk,Thin.basic h.std hg hr, Thin.context h.std hg hr ?_⟩
  rw [show M.length-1=r+L by omega,← h.one_step]
  exact (hn 0).ot_o

theorem indirect (hp : Ytosk.par M 0 (r+L) = some q) (hne : q ≠ r) :
    Ytosk.par M 0 q = some r ∧ col M (r+L) = bump M q ∧ CL M q = [] := by
  obtain ⟨hX,hJ⟩ := sInvXJ_std h.std.1 h.std.2
  have ha := anc0_par h.anc (by have := h.pos;omega) hp
  have := ha.le
  obtain ⟨pq,hpq⟩ := par0_of_anc ha hne.symm
  have he : r + (q-r) = q := by omega
  have hh := t2_qn_struct (qp:=q-r) (pq:=pq) hX hJ h.len h.par (by rw [he];exact hp)
    (by omega) (by rw [he];exact hpq)
  rw [he] at hh
  obtain ⟨hb,hq,_,hq',_⟩ := hh
  obtain ⟨d,e,_,_,hd,he⟩ := h.delta
  exact ⟨qn_par0_q h.len h.pos h.anc hp hd (le_refl 2) he h.heights.1 (par1_entry_lt h.one)
    (by intro i hi;rw [hpq] at hi;cases hi;exact hq) h.one hne hb hJ h.inv.r0p h.inv.bumpE2,hb,hq'⟩

#print axioms setup
#print axioms indirect
end Case
end Ytosk.Inverse.ThirdRow
