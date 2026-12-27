import Inverse.VaultThirdDirect

/-! # Induction at a root with a final direct child -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Direct
variable {K : List Nat}

def siblings (P : Mat) (p : Nat) := (children P 0).filter (fun j => decide (j < p))
def old (M : Mat) (L : Nat) := terms (lower M) (siblings (lower M) (0+L))
def raw (M : Mat) (L : Nat) := sumN (old M L)

structure Root (M : Mat) (L : Nat) : Prop extends Case M 0 L where
  child : 0+L ∈ children (lower M) 0
  sub : (valuation (lower M)).v 0 = z

namespace Root
variable (h : Root M L)
include h

theorem initial : Prefix (lower M) (0+L) (siblings (lower M) (0+L)) := by
  have hh := h.cut (le_refl 2)
  have he := h.first (le_refl 2)
  have hl : (lower M).length = 0+L+1 := by rw [← he,List.length_take,Nat.min_eq_left hh.size]
  refine ⟨by rw [← he];exact Sibling.take hh.std,hl,
    by rw [← he,entry_take _ _ (by omega),hh.zero],?_,?_⟩
  · exact split_last_max _ _ (children_sorted _ _) h.child (fun j hj => by
      have := (mem_children hj).2;omega)
  exact fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2

theorem partial_at (hn : 2 ≤ n) : Socket.Partial (lower M) (0+L) (valuation (expand M n)) := by
  rw [← h.first hn];exact (h.cut hn).partial_read

theorem compute (hn : 2 ≤ n) :
    (valuation (expand M n)).o 0 =
      sf (psi z (sf (add (raw M L) ((valuation (expand M n)).o (0+L)))) z) := by
  rw [h.initial.value (h.partial_at hn),h.sub];rfl

theorem previous (hg : Good (expand M 2)) (hn : 2 ≤ n) (hi : 0 < i) (hi' : i < 0+L) :
    ValidAt (expand M n) (valuation (expand M n)) i := by
  have hh := hi'.trans (h.cut (le_refl 2)).size
  rw [cut_valid (h.cut hn) hi',h.first hn,h.initial.valid (h.partial_at hn) hi hi',
    ← h.initial.valid (h.partial_at (le_refl 2)) hi hi',← h.first (le_refl 2),
    ← cut_valid (h.cut (le_refl 2)) hi']
  exact ⟨hg.ot_o i hh,hg.ot_v i hh,hg.dec i hh⟩

theorem sorted (hg : Good (expand M 2)) :
    (nzs (old M L)).Pairwise (fun a b => b ≤ a) := by
  have hh := h.cut (le_refl 2)
  have hx := (mem_children h.child).1
  have hl := hx.trans hh.size
  have hv := (cut_valid hh hx).mp ⟨hg.ot_o 0 hl,hg.ot_v 0 hl,hg.dec 0 hl⟩
  have he := hv.2.2
  rw [h.first (le_refl 2),cvals,h.initial.map (h.partial_at (le_refl 2)),nzs,List.filter_append,
    List.pairwise_append] at he
  exact he.1

theorem loop (hg : Good (expand M 2)) {U Y : Nat → T}
    (hstart : (valuation (expand M 2)).o (0+L) = U 0)
    (hnext : ∀ n, transport M 0 (0+L) (Y n) = U (n+1))
    (heval : ∀ n, sf (psi z (sf (add (raw M L) (U n))) z) = Y n)
    (hot : ∀ n, isOT (Y n) = true)
    (hbound : ∀ n, ∀ q ∈ nzs (old M L), U n ≤ q) (n : Nat) :
    Good (expand M (n+2)) ∧ (valuation (expand M (n+2))).o (0+L) = U n ∧
      (valuation (expand M (n+2))).o 0 = Y n := by
  have hv (m) (he : (valuation (expand M (m+2))).o (0+L) = U m) :
      (valuation (expand M (m+2))).o 0 = Y m := by rw [h.compute (by omega),he,heval]
  induction n with
  | zero => exact ⟨hg,hstart,hv 0 hstart⟩
  | succ n ih =>
    obtain ⟨hu,ht⟩ := h.copied (by omega : 2 ≤ n+2) ih.1
    rw [ih.2.2,hnext] at hu
    refine ⟨?_,hu,hv (n+1) hu⟩
    have hn : 2 ≤ n+3 := by omega
    have step (i) (hi : i < (expand M (n+3)).length) :
        ValidAt (expand M (n+3)) (valuation (expand M (n+3))) i := by
      rcases lt_or_ge i (0+L) with hlt|hle
      · rcases Nat.eq_zero_or_pos i with rfl|hp
        · rw [cut_valid (h.cut hn) hlt,h.first hn]
          refine ⟨by rw [hv (n+1) hu];exact hot _,?_,?_⟩
          · rw [(Ladder.frozen h.initial.std h.initial.len h.initial.zero h.initial.fixed
              (by simp [mask]) (h.partial_at hn) hlt).1,h.sub];rfl
          rw [cvals,h.initial.map (h.partial_at hn),hu,nzs,List.filter_append,List.pairwise_append]
          refine ⟨h.sorted hg,List.Pairwise.filter _ (List.pairwise_singleton _ _),?_⟩
          intro q hq y hy
          rw [List.mem_singleton.mp (List.mem_filter.mp hy).1]
          exact hbound _ _ hq
        exact h.previous hg hn hp hlt
      exact ht i hle hi
    exact ⟨fun i hi => (step i hi).1,fun i hi => (step i hi).2.1,fun i hi => (step i hi).2.2⟩

#print axioms compute
#print axioms loop
end Root
end Direct
end Ytosk.Inverse.ThirdRow
