import Inverse.VaultFlatFrame

/-! # Exact agreement for every copy count from two onwards -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Socket.Path (spine)

structure Path (M : Mat) (r L : Nat) (π : Nat → Bool) : Prop where
  equal : (valuation (M.take (r+L))).o r = omid M r L (valuation M)
  start : π 0 = true
  end_at : π (r+L) = true
  still : fixed M π = true
  pre : (List.range r).all (check M r π (valuation M)) = true

namespace Case
variable (h : Case M r L) (hn : 2 ≤ n)
include h

variable (ht : Path M r L π)
include ht hn

theorem along (hi : i < r) (hπ : π i = true) :
    (valuation (copies M r L n)).o i = fs ((valuation M).o i) (natT (index M r L n)) := by
  suffices ∀ m i, r-i ≤ m → i < r → π i = true →
      (valuation (copies M r L n)).o i = fs ((valuation M).o i) (natT (index M r L n)) from
    this _ i le_rfl hi hπ
  intro m
  induction m with
  | zero => intros;omega
  | succ m ih =>
    intro i hm hi hπ
    have hh := List.all_eq_true.mp ht.pre i (List.mem_range.mpr hi)
    rw [check,if_pos hπ] at hh
    split at hh
    · contradiction
    rename_i j K he
    have hk : Ytosk.children M i = K.reverse ++ [j] := by simpa using congrArg List.reverse he
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff] at hh
    obtain ⟨⟨⟨⟨⟨⟨hj,hj'⟩,hq⟩,hl⟩,hb⟩,hu⟩,hf⟩ := hh
    apply h.read hn ht.still ht.end_at hi hk hj hq _
      ⟨hb,fun h' => hu (Bool.and_eq_true_iff.mpr h')⟩ ht.equal _ hf
    · intro k h'
      exact of_decide_eq_true (List.all_eq_true.mp hl _ (by simpa using h'))
    intro hjr
    have := (mem_children (show j ∈ Ytosk.children M i by simp [hk])).1
    exact ih j (by omega) hjr hj'

variable (ha : Atomic M) (hr : 0 < r)
include ha hr

theorem exact :
    evaluate (expand M n) = fs (evaluate M) (natT (index M r L n)) := by
  have hs := h.standard_step n
  have hnM : Atomic (copies M r L n) :=
    ⟨List.length_pos_iff.mp (by rw [h.length];omega),
      fun _ hi hl => positive ha h.len (.inl hr.ne') hi hl⟩
  rw [h.step,Weak.atomic_root hnM hs.1 hs.2,Weak.atomic_root ha h.std.1 h.std.2]
  exact h.along hn ht hr ht.start

omit hn in
theorem covers (hc : cof (evaluate M) = .omega) : Remaining.At M := by
  have ho : isOT (evaluate M) = true := by
    rw [Weak.atomic_root ha h.std.1 h.std.2]
    exact h.good.ot_o 0 (List.length_pos_iff.mpr ha.1)
  refine ⟨ho,fun i => ⟨i+2,le_rfl,?_⟩⟩
  rw [h.exact (by omega : 2 ≤ i+2) ht ha hr]
  exact ⟨(Nested.increasing hc (by unfold index; split <;> omega : i < index M r L (i+2))).le,(Normal.omega_ot ho hc _).2⟩

#print axioms exact
#print axioms covers
end Case
end Ytosk.Inverse.Horizontal

