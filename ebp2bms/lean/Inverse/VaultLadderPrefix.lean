import Inverse.VaultLadderTerms

/-! # Restriction to two copies, with only the final output left free -/
namespace Ytosk.Inverse.Ladder
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Socket.Path (spine quiet safe)
open Horizontal (fixed)

namespace Case
variable (h : Case M r d e)
include h

theorem hole (n : Nat) : Socket.Hole (expand M (n+2)) (r+1) := by
  have b := h.shape (n+2)
  have hl := b.len
  refine ⟨by omega,e2_of_col (b.item 1 (by omega)),?_,?_⟩
  · intro j hj hj'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ j by omega)
    rw [e0_of_col (b.item 1 (by omega)),e0_of_col (b.item k (by omega))];omega
  intro i j hi hi' hu
  obtain ⟨k,he⟩ : ∃ k, i = r+k+1 := ⟨i-(r+1),by omega⟩
  rw [he,b.none (by omega)] at hu;contradiction

theorem partial_read (n : Nat) :
    Socket.Partial (expand M 2) (r+1) (valuation (expand M (n+2))) := by
  have hs := h.standard_step (n+2)
  have hb := h.hole n
  have he : (expand M (n+2)).take (r+1+1) = expand M 2 := by
    obtain ⟨Q,hq⟩ := expansion_prefix M (by omega : 2 ≤ n+2)
    rw [hq,show r+1+1 = (expand M 2).length from (h.shape 2).len.symm,List.take_left]
  intro i hi
  rw [← he,hb.same_o hi,hb.same_v hi]
  exact consistent hs.1 hs.2 i (hi.trans hb.size)
end Case

theorem frozen (hs : standard N) (hl : N.length = p+1) (hz : entry N 2 p = 0)
    (ht : fixed N π = true) (hp : π p = true) (hc : Socket.Partial N p σ)
    (hi : i < p) :
    σ.v i = (valuation N).v i ∧ (π i = false → σ.o i = (valuation N).o i) := by
  obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
  suffices ∀ m i, i < p →
      (rk false i < m → σ.v i = (valuation N).v i) ∧
      (rk true i < m → π i = false → σ.o i = (valuation N).o i) by
    have hh := this (rk false i + rk true i + 1) i hi
    exact ⟨hh.1 (by omega),hh.2 (by omega)⟩
  intro m
  induction m with
  | zero => intros;constructor <;> intros <;> omega
  | succ m ih =>
    intro i hi
    have hlen : i < N.length := by omega
    obtain ⟨hv,ho,hv'⟩ := hr i hlen
    obtain ⟨hf,hq⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ht i (List.mem_range.mpr hlen))
    have he := consistent hs.1 hs.2 i hlen
    have hx (k : Nat) (hk : k < N.length) (hb : π k = false) : k < p := by
      have hn : k ≠ p := by rintro rfl;rw [hp] at hb;contradiction
      omega
    constructor
    · intro hm
      rw [(hc i hi).2,he.2]
      apply vRhs_congr
      · intro j h₁ hu
        have := (hv' h₁).1 j hu
        exact (ih j ((par_lt _ _ _ _ hu).trans hi)).1 (by omega)
      · intro j h₁ h₂ hu
        have := (hv' h₁).2.1 h₂ j hu
        have hj : j < p := by
          have := upg_lt hlen hu
          have hn : j ≠ p := by rintro rfl;have := upg_target_e2 hu;omega
          omega
        exact (ih j hj).1 (by omega)
      intro j hj h₁ h₂ hb k hk
      have := (hv' h₁).2.2 h₂ j hj hb k hk
      have hh := List.all_eq_true.mp hf j hj
      simp only [hb,ne_eq,not_true_eq_false,decide_false,Bool.false_or] at hh
      have h' : π k = false := by simpa using List.all_eq_true.mp hh _ hk
      exact (ih k (hx k (mem_children hk).2 h')).2 (by omega) h'
    intro hm hπ
    rw [(hc i hi).1,he.1]
    apply oRhs_congr ((ih i hi).1 (by omega))
    intro j hj hb hu
    have := ho _ hj hb hu
    rw [hπ,Bool.false_or] at hq
    have h' : π j = false := by simpa using List.all_eq_true.mp hq _ hj
    exact (ih j (hx j (mem_children hj).2 h')).2 (by omega) h'

#print axioms frozen
#print axioms Case.partial_read
end Ytosk.Inverse.Ladder
