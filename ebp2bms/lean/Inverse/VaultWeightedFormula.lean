import Inverse.VaultWeightedKids

/-! # Evaluate every horizontal repetition on the same three-copy matrix -/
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

/-- The only varying list is at the parent of r. One child of M[3]
is read n+1 times. All subscripts are recomputed on this fixed graph. -/
def value (M : Mat) (r L n : Nat) :=
  (run (expand M 3) (kids M r L (n+3)) (2*M.length)).o 0

namespace Case
variable (h : Case M r L)
include h

theorem simulation (hn : 3 ≤ n) (hr : Rk M rk) :
    Match (copies M r L n) (copies M r L 3) (kids M r L n)
      (Link r L n (cutoff rk r L)) (indexRank rk r L) :=
  ⟨fun _ _ _ _ => down,fun _ _ _ => h.cols hn,fun _ _ _ => h.children_eq hn,
    fun _ _ _ => h.parents hn,fun _ _ => h.upgrades hn hr⟩

theorem formula (ha : Atomic M) (hr : 0 < r) (n : Nat) :
    evaluate (expand M (n+3)) = value M r L n := by
  have hn : 3 ≤ n+3 := by omega
  obtain ⟨rk,hrk⟩ := rk_std h.std.1 h.std.2
  obtain ⟨q,hq,hb⟩ := compress_rank hrk
  have hs := h.standard_step (n+3)
  have ha' : Atomic (copies M r L (n+3)) :=
    ⟨List.length_pos_iff.mp (by rw [h.length];omega),
      fun _ hi hl => positive ha h.len (.inl hr.ne') hi hl⟩
  rw [h.step,Weak.atomic_root ha' hs.1 hs.2,value,h.step]
  apply ((h.simulation hn hq).agrees (h.rank hn hq) (consistent hs.1 hs.2) _
    (h.inside hr)).1 0 (.pre hr)
  rw [indexRank,phi0_lt hr]
  exact hb 0 (List.length_pos_iff.mpr ha.1) true

#print axioms simulation
#print axioms formula
end Case
end Weighted
end Ytosk.Inverse.Horizontal
