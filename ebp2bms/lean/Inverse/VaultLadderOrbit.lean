import Inverse.VaultLadderCases

/-! # The staircase as an unconditional recurrence, including changing subscripts -/
namespace Ytosk.Inverse.Ladder
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}


def shift (v : T) := sf (add v one)

def chain (v : T) : Nat → T
  | 0 => sf (Om v)
  | n+1 => sf (psi v (sumN [chain (shift v) n]) z)

namespace Run
variable (h : Run N r d e (n+2)) (hc : Cons N ρ)
include h hc

theorem step_v (hi : i+1 < n+2) : ρ.v (r+i+1) = shift (ρ.v (r+i)) := by
  have he : col N (r+i+1) = (d+(i+1),e+(i+1),0) := h.item _ hi
  have hn : entry N 1 (r+i+1) ≠ 0 := by rw [e1_of_col he];omega
  rw [(hc _ (by have := h.len;omega : r+i+1 < N.length)).2,vRhs,if_neg hn,
    e2_of_col he,if_pos rfl,(h.parent hi).2,h.none hi]
  rfl

theorem read (he : i+j = n+1) : ρ.o (r+i) = chain (ρ.v (r+i)) j := by
  induction j generalizing i with
  | zero =>
    rw [(hc _ (by have := h.len;omega : r+i < N.length)).1,oRhs,
      children_last (by have := h.len;omega : r+i+1 = N.length)]
    rfl
  | succ j ih =>
    have hi : i+1 < n+2 := by omega
    have hh : col N (r+i+1) = (d+(i+1),e+(i+1),0) := h.item _ hi
    rw [(hc _ (by have := h.len;omega : r+i < N.length)).1,oRhs,h.children_eq hi,
      List.map_singleton,Lift.clean (e2_of_col hh),Nat.add_assoc r i 1,
      ih (by omega : i+1+j = n+1),← Nat.add_assoc r i 1,h.step_v hc hi,chain]

end Run

namespace Case
variable (h : Case M r d e)
include h

theorem two : Pivot.Case (expand M 2) r 1 1 := by
  have b := h.shape 2
  have hb : col (expand M 2) r = (d,e,0) := b.item 0 (by decide)
  have he := b.item 1 (by decide)
  refine ⟨h.standard_step 2,b.len.symm,by decide,?_,(b.parent (by decide : 0+1 < 2)).2,e2_of_col he⟩
  rw [e0_of_col hb,e0_of_col he]

theorem first_sub (n : Nat) :
    (valuation (expand M (n+2))).v r = (valuation (expand M 2)).v r := by
  let D := expand M 2
  let σ := valuation (expand M (n+2))
  have hd := h.two
  have hs := h.standard_step (n+2)
  have hl : r+1+1 = D.length := hd.len
  obtain ⟨q,hq⟩ := rk_std hd.std.1 hd.std.2
  have hi : r+1 < D.length := by omega
  have h₁ : entry D 1 (r+1) ≠ 0 := by rw [e1_of_col ((h.shape 2).item 1 (by decide))];omega
  have hlt : q false r < q true (r+1) :=
    ((hq _ hi).2.2 h₁).1 r hd.par |>.trans (hq _ hi).1
  have ht : Pivot.Until D q (q true (r+1)) σ := by
    intro i hi'
    rcases (show i ≤ r+1 by omega).eq_or_lt with rfl|h'
    · refine ⟨fun hh => (lt_irrefl _ hh).elim,fun _ => ?_⟩
      rw [vRhs,if_neg h₁,if_pos hd.zero,hd.par,(h.shape 2).none (by decide : 0+1 < 2)]
      exact (h.shape (n+2)).step_v (consistent hs.1 hs.2) (by omega : 0+1 < n+2)
    have hh := h.partial_read n i h'
    exact ⟨fun _ => hh.1,fun _ => hh.2⟩
  exact ((Pivot.agree (consistent hd.std.1 hd.std.2) hq ht (by omega : r < D.length)).2 hlt).symm

theorem orbit (ha : Atomic M) (n : Nat) :
    evaluate (expand M (n+2)) =
      Pivot.read (expand M 2) 0 (chain (shift ((valuation (expand M 2)).v r)) n) := by
  have hs := h.standard_step (n+2)
  have hc := consistent hs.1 hs.2
  have hb := h.shape (n+2)
  rw [Weak.atomic_root (h.atomic ha (by omega)) hs.1 hs.2,h.two.forced (h.partial_read n) (by omega),
    hb.read hc (by omega : 1+n = n+1)]
  have he : (valuation (expand M (n+2))).v (r+1) = shift ((valuation (expand M (n+2))).v r) :=
    hb.step_v hc (by omega : 0+1 < n+2)
  rw [he,h.first_sub]

#print axioms first_sub
#print axioms orbit
end Case
end Ytosk.Inverse.Ladder
