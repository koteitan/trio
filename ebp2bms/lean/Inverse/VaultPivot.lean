import Inverse.VaultSocketCases

/-! # Uniqueness before a specified dependency rank, without equations for later calls -/
namespace Ytosk.Inverse.Pivot
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

def Until (N : Mat) (rk : Bool → Nat → Nat) (m : Nat) (σ : Valn) : Prop :=
  ∀ i, i < N.length →
    (rk true i < m → σ.o i = oRhs N σ i) ∧
    (rk false i < m → σ.v i = vRhs N σ i)

theorem agree (hc : Cons N ρ) (hr : Rk N rk)
    (ht : Until N rk m σ) (hi : i < N.length) :
    (rk true i < m → ρ.o i = σ.o i) ∧
    (rk false i < m → ρ.v i = σ.v i) := by
  induction m generalizing i with
  | zero => constructor <;> intro h <;> omega
  | succ m ih =>
    have ht' : Until N rk m σ := fun k hk =>
      ⟨fun h => (ht k hk).1 (by omega),fun h => (ht k hk).2 (by omega)⟩
    obtain ⟨hv,ho,hv'⟩ := hr i hi
    constructor
    · intro h
      rw [(hc _ hi).1,(ht _ hi).1 h]
      apply oRhs_congr ((ih ht' hi).2 (by omega))
      intro j hj hn hu
      have := ho _ hj hn hu
      exact (ih ht' (mem_children hj).2).1 (by omega)
    intro h
    rw [(hc _ hi).2,(ht _ hi).2 h]
    apply vRhs_congr
    · intro j h₁ hp
      have := (hv' h₁).1 _ hp
      exact (ih ht' ((par_lt _ _ _ _ hp).trans hi)).2 (by omega)
    · intro j h₁ h₂ hu
      have := (hv' h₁).2.1 h₂ _ hu
      exact (ih ht' (upg_lt hi hu)).2 (by omega)
    intro j hj h₁ h₂ hb k hk
    have := (hv' h₁).2.2 h₂ j hj hb k hk
    exact (ih ht' (mem_children hk).2).1 (by omega)

structure Case (M : Mat) (r L d : Nat) : Prop where
  std : standard M
  len : r + L + 1 = M.length
  pos : 0 < L
  delta : entry M 0 (r+L) = entry M 0 r + d
  par : Ytosk.par M 1 (r+L) = some r
  zero : entry M 2 (r+L) = 0

namespace Case
variable (h : Case M r L d)
include h

theorem anc : Anc0 M r (r+L) := anc0_of_par M 1 _ _ h.par

theorem inv : SInv M := ((sInvX_std' h.std.1).resolve_left h.std.2).toSInv

theorem track : ∀ s, Anc0 M r s → Anc0 M s (r+L) → s ≠ r → s ≠ r+L →
    entry M 1 r < entry M 1 s :=
  hpath_of_par1 h.par h.anc (by have := h.pos;omega)

theorem height : entry M 2 r ≤ 1 := h.inv.z2 r

theorem step (n : Nat) : expand M n = TRIO.gexp M r L d 0 n := by
  have h₁ := h.len
  have h₂ := h.pos
  have hx : M.length-1 = r+L := by omega
  have hh := par1_entry_lt h.par
  have hs : TRIO.srow M (M.length-1) = 1 := by
    rw [hx,TRIO.srow,← entry_eq,← entry_eq,h.zero];split_ifs <;> omega
  rw [expand_eq_gexp M n (by omega) (fun e => by
    have := e.2.1;rw [hx,← entry_eq] at this;omega) (by rw [hs,hx];exact h.par),hs,hx]
  simp only [← entry_eq,h.delta,Nat.add_sub_cancel_left]
  rfl

theorem standard_step (n : Nat) : standard (TRIO.gexp M r L d 0 n) := by
  rw [← h.step]
  exact (trio.step (⟨_,h.std⟩ : trio.State) n).2

end Case
#print axioms agree
#print axioms Case.step
end Ytosk.Inverse.Pivot

