import Inverse.VaultThirdBoundary

/-! # The same two finite systems of equations work for arbitrarily many copies -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Block

def Outside (M : Mat) (r : Nat) (σ : Valn) :=
  ∀ i, i < r → ¬ DepS M (SR r) false i → σ.v i = (valuation M).v i

theorem outside_pull (h : Outside M r σ) : Outside M r (pull r L σ) := by
  intro i hi he
  simp [pull,sft,Nat.not_le_of_gt hi,h i hi he]

section
variable (h : Case M r L)
include h

theorem outside (hn : 1 ≤ n) : Outside M r (valuation (expand M n)) := by
  obtain ⟨d,e,_,_,hd,he⟩ := h.delta
  have hs := h.standard_step n
  have hu := ((sInvX_std' hs.1).resolve_left hs.2).toSInv.uat
  have hc := consistent hs.1 hs.2
  obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
  rw [h.step hd he n] at hu hc hr ⊢
  intro i hi
  exact (agree_gexp h.len h.pos h.anc hd hn h.heights.1 h.inv.uat hu
    (consistent h.std.1 h.std.2) hc hr i hi).2

theorem earlier (hn : 1 ≤ n) (ho : Outside M r σ) (hi : r < i)
    (hl : i < (expand M n).length) (hj : j < r)
    (hp : par (expand M n) 1 i = some j ∨ upg (expand M n) i = some j) :
    σ.v j = (valuation M).v j := by
  obtain ⟨d,e,hd,he,hd₀,he₀⟩ := h.delta
  have hx : TRIO.le1 M r (r+L) :=
    ((par2_iff M (by have := h.len;omega : r+L < M.length)).mp h.par).2.2.2.2.1
  rw [h.step hd₀ he₀ n] at hl hp
  exact ho j hj (tgt_lt_r_not_dep h.len h.pos h.anc hd₀ (by omega : 2 ≤ n+1)
    hd he hx h.heights.1 (sInvXJ_std h.std.1 h.std.2).1.loc.2.2.2 hi hl hp hj)

theorem finish (hs : Solves (expand M 1) r σ) (ho : Outside M r σ) :
    Boundary M (expand M 1) r (expand M 1).length σ := by
  exact ⟨fun _ _ => earlier h le_rfl ho,fun i hi _ hl => hs.out _ hi hl,
    fun i hi _ hl => hs.sub _ hi hl,fun i j _ hj => (mem_children hj).2.le,by intro;omega⟩

theorem initial (hn : 2 ≤ n) (hs : Solves (expand M n) r σ) (ho : Outside M r σ) :
    Boundary M (expand M 2) r (r+L) σ := by
  have a := h.cut (le_refl 2)
  have b := h.cut hn
  have he := (h.first hn).trans (h.first (le_refl 2)).symm
  refine ⟨fun _ _ => earlier h (by decide : 1 ≤ 2) ho,?_,?_,fun _ _ hi => a.kid hi,
    fun _ => ⟨a.zero,fun _ => a.back⟩⟩
  · intro i hi hi' _
    rw [hs.out _ hi (hi'.trans b.size),← b.same_o hi',he,a.same_o hi']
  intro i hi hi' _
  rw [hs.sub _ hi (hi'.trans_lt b.size)]
  rcases hi'.eq_or_lt with rfl|hi'
  · have h₁ := par1_entry_lt (h.parent hn)
    have h₂ := par1_entry_lt (h.parent (le_refl 2))
    rw [vRhs,vRhs,b.zero,a.zero,h.parent hn,h.parent (le_refl 2),h.upgrade hn,
      if_neg (show entry (expand M n) 1 (r+L) ≠ 0 by omega),
      if_neg (show entry (expand M 2) 1 (r+L) ≠ 0 by omega),if_pos rfl,if_pos rfl]
  rw [← b.same_v hi',he,a.same_v hi']

#print axioms initial
#print axioms outside
end
end Block
end Ytosk.Inverse.ThirdRow
