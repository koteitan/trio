import Inverse.VaultWeightedRoot

/-! # Copies are indistinguishable until the upgrade of their last column -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Weighted
variable {W : Nat → List Nat} {R : Nat → Nat → Nat → Prop} {l l' : List Nat}

variable {c₀ s₀ t₀ : Nat}

def Near (n c₀ m k j : Nat) := m < c₀ ∨ (k+1 < n ↔ j+1 < 3)

inductive Link (r L n c₀ m : Nat) : Nat → Nat → Prop
  | pre {i : Nat} : i < r → Link r L n c₀ m i i
  | copy {k j q : Nat} : k < n → j < 3 → q < L → Near n c₀ m k j →
      Link r L n c₀ m (r+(k*L+q)) (r+(j*L+q))

theorem down (h : Link r L n c₀ m i j) (ht : t₀ ≤ m) : Link r L n c₀ t₀ i j := by
  cases h with
  | pre hi => exact .pre hi
  | copy hk hj hq he => exact .copy hk hj hq (he.imp (fun _ => by omega) id)

theorem align (hk : k < n) (hj : j < 3) (he : Near n c₀ m k j) (hi : i < r+L) :
    Link r L n c₀ m (shk r (k*L) i) (shk r (j*L) i) := by
  rcases lt_or_ge i r with h|h
  · rw [shk_lt h,shk_lt h];exact .pre h
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [shk_B,shk_B]
  exact .copy hk hj (by omega) he

def indexRank (rk : Bool → Nat → Nat) (r L : Nat) := fun b i => rk b (phi0 r L i)
def cutoff (rk : Bool → Nat → Nat) (r L : Nat) := rk false (r+(L-1))

namespace Case
variable (h : Case M r L) (hn : 3 ≤ n)
include h hn

theorem cols (hl : Link r L n c₀ m i j) :
    col (copies M r L n) i = col (copies M r L 3) j := by
  unfold copies
  cases hl with
  | pre hi =>
    have := h.pos
    rw [col_pre0 h.len h.pos h.par (by omega) (by omega),col_pre0 h.len h.pos h.par (by omega) (by omega)]
  | copy hk hj hq he => rw [col_copy0 h.len hk hq,col_copy0 h.len hj hq]

theorem parents (hl : Link r L n c₀ m i j) :
    Option.Rel (Link r L n c₀ m)
      (Ytosk.par (copies M r L n) 1 i) (Ytosk.par (copies M r L 3) 1 j) := by
  unfold copies
  cases hl with
  | pre hi =>
    rw [par1_pre0 h.len h.pos h.par (by omega) hi,par1_pre0 h.len h.pos h.par (by omega) hi]
    cases he : Ytosk.par M 1 _ with
    | none => exact .none
    | some j => exact .some (.pre ((par_lt _ _ _ _ he).trans hi))
  | copy hk hj hq he =>
    rw [par1_copy0 h.len h.pos h.par (by omega) hk hq,par1_copy0 h.len h.pos h.par (by omega) hj hq]
    cases hp : Ytosk.par M 1 _ with
    | none => exact .none
    | some j =>
      have := par_lt _ _ _ _ hp
      exact .some (align hk hj he (by omega))

theorem rank (hr : Rk M rk) : Rk (copies M r L n) (indexRank rk r L) :=
  rk_N0 h.len h.pos h.par (by omega) h.inv.r0p h.inv.z2 h.e2 (by omega) hr

theorem upgrades (hr : Rk M rk)
    (hl : Link r L n (cutoff rk r L) (indexRank rk r L false i) i j) :
    Option.Rel (fun a b => Link r L n (cutoff rk r L) (indexRank rk r L false a) a b)
      (upg (copies M r L n) i) (upg (copies M r L 3) j) := by
  have ht := h.len
  have hp := h.pos
  have hx {i t : Nat} (hi : i < r+L) (he : upg M i = some t) : rk false t < rk false i := by
    obtain ⟨h₁,h₂⟩ := upg_e12 he
    exact ((hr i (by omega)).2.2 h₁).2.1 (by have := h.inv.z2 i;omega) t he
  unfold copies
  cases hl with
  | @pre i hi =>
    rw [upg_pre0 h.len h.pos h.par (by omega) (by omega),upg_pre0 h.len h.pos h.par (by omega) (by omega)]
    cases he : upg M i with
    | none => exact .none
    | some t =>
      have := upg_le he
      rcases (show t ≤ r by omega).eq_or_lt with h'|h'
      · subst t
        apply Option.Rel.some
        simpa using (Link.copy (r:=r) (n:=n) (c₀:=cutoff rk r L)
          (m:=indexRank rk r L false r) (by omega : 0 < n) (by decide : 0 < 3) hp (.inr (by omega)))
      exact .some (.pre h')
  | @copy k j q hk hj hq he =>
    rw [indexRank,phi0_copy hq] at he
    by_cases hb : q+1 < L
    · rw [upg_copy0 h.len hp h.par (by omega) hk hb,upg_copy0 h.len hp h.par (by omega) hj hb]
      cases hu : upg M (r+q) with
      | none => exact .none
      | some t =>
        have hw := upg_le hu
        have hl : t < r+L := by omega
        apply Option.Rel.some
        simp only [indexRank,phi0_shk h.len hp h.par (le_refl 1) hl]
        exact down (align hk hj he hl) (hx (by omega) hu).le
    have hq' : q = L-1 := by omega
    subst q
    have hh := he.resolve_left (lt_irrefl _)
    by_cases hl : k+1 < n
    · rw [upg_copy_last0 h.len hp h.par (by omega) h.inv.r0p h.inv.z2 h.e2 hl,
        upg_copy_last0 h.len hp h.par (by omega) h.inv.r0p h.inv.z2 h.e2 (hh.mp hl)]
      cases hu : upg M (r+(L-1)) with
      | none => exact .none
      | some t =>
        have htr := upg_xm1_le h.len hp h.par h.inv.r0p h.e2 hu
        apply Option.Rel.some
        simp only
        split
        · subst t
          have hy := hx (by omega) hu
          have hf : indexRank rk r L false (r+(k+1)*L) = rk false r := by
            simpa [indexRank] using congrArg (rk false) (phi0_copy (r:=r) (k:=k+1) hp)
          rw [hf]
          simpa using (Link.copy (r:=r) (n:=n) (c₀:=cutoff rk r L) (m:=rk false r)
            hl (hh.mp hl) hp (.inl hy))
        exact .pre (by omega)
    rw [show k = n-1 by omega,show j = 3-1 by omega,upg_none_last0 h.len hp h.par (by omega),
      upg_none_last0 h.len hp h.par (by omega)]
    exact .none

#print axioms upgrades
end Case
end Weighted
end Ytosk.Inverse.Horizontal
