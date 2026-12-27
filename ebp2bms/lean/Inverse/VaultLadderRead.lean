import Inverse.VaultLadderPrefix

/-! # Exact fundamental sequences for a final staircase -/
namespace Ytosk.Inverse.Ladder
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {π : Nat → Bool} {g k q : Nat}

open Horizontal (fixed check through)
open Socket.Path (quiet spine)

def atLimit (M N : Mat) (π : Nat → Bool) : Valn :=
  ⟨fun i => if π i then (valuation M).o i else (valuation N).o i, (valuation N).v⟩

structure Route (M N : Mat) (r : Nat) (π : Nat → Bool) : Prop where
  two : N = expand M 2
  start : π 0 = true
  last : π (r+1) = true
  still : fixed N π = true
  tail : app (base ((valuation N).v r)) (natT (offset ((valuation N).v r))) = (valuation N).v r
  endval : (atLimit M N π).o r = top ((valuation N).v r)
  good : ∀ i, i ≤ r → isOT ((atLimit M N π).o i) = true
  path : (List.range r).all (check N r π (atLimit M N π)) = true

namespace Case
variable (h : Case M r d e) (a : Route M N r π)
include h a

theorem pre (n : Nat) (hi : i ≤ r) :
    (valuation (expand M (n+2))).v i = (valuation N).v i ∧
    (π i = false → (valuation (expand M (n+2))).o i = (atLimit M N π).o i) := by
  have he := a.two
  subst N
  have hh := frozen (h.standard_step 2) (h.shape 2).len (e2_of_col ((h.shape 2).item 1 (by decide)))
    a.still a.last (h.partial_read n) (by omega : i < r+1)
  exact ⟨hh.1,fun h' => by simp [atLimit,h',hh.2 h']⟩

theorem root (n : Nat) :
    (valuation (expand M (n+2))).o r = fs ((atLimit M N π).o r) (natT (offset ((valuation N).v r)+(n+1))) := by
  have hs := h.standard_step (n+2)
  have hv := (h.pre a n le_rfl).1
  have ho := a.good r le_rfl
  rw [a.endval,← hv] at ho ⊢
  have hh := a.tail
  rw [← hv] at hh
  have he := (h.shape (n+2)).node (consistent hs.1 hs.2) hh ho (by omega : 0 ≤ n)
  rw [(seq hh _).2];simpa [natT] using he

theorem along (n : Nat) (hi : i ≤ r) (hπ : π i = true) :
    (valuation (expand M (n+2))).o i = fs ((atLimit M N π).o i) (natT (offset ((valuation N).v r)+(n+1))) := by
  suffices ∀ m i, r-i ≤ m → i ≤ r → π i = true →
      (valuation (expand M (n+2))).o i = fs ((atLimit M N π).o i) (natT (offset ((valuation N).v r)+(n+1))) from
    this _ i le_rfl hi hπ
  intro m
  induction m with
  | zero =>
    intro i hi hi' _
    rw [show i = r by omega,h.root a]
  | succ m ih =>
    intro i hm hi hπ
    rcases hi.eq_or_lt with rfl|hi'
    · exact h.root a n
    have hh := List.all_eq_true.mp a.path i (List.mem_range.mpr hi')
    rw [check,if_pos hπ] at hh
    split at hh
    · contradiction
    rename_i j K he
    have hk : children N i = K.reverse ++ [j] := by simpa using congrArg List.reverse he
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff] at hh
    obtain ⟨⟨⟨⟨⟨⟨hj,hj'⟩,hq⟩,hl⟩,hb⟩,hu⟩,hf⟩ := hh
    have hlt := (mem_children (show j ∈ children N i by simp [hk])).1
    have hh' := ih j (by omega) hj hj'
    have hq' : K.reverse.map (cnt N (valuation (expand M (n+2))) i) =
        K.reverse.map (cnt N (atLimit M N π) i) := by
      apply List.map_congr_left
      intro k hk'
      have hl' : k < r := of_decide_eq_true (List.all_eq_true.mp hl _ (by simpa using hk'))
      have h' := (h.pre a n hl'.le).2 (by simpa using List.all_eq_true.mp hq _ hk')
      simp [cnt,h']
    obtain ⟨harg,ho⟩ := through hf (a.good _ hi) (offset ((valuation N).v r)+(n+1)) (by omega)
    have hc : Socket.Partial N (r+1) (valuation (expand M (n+2))) := by
      rw [a.two];exact h.partial_read n
    rw [(hc i (by omega)).1,oRhs,(h.pre a n hi).1,hk,List.map_append,hq',List.map_singleton,
      sumN_snoc,cnt,if_neg hb,if_neg (fun h' => hu (Bool.and_eq_true_iff.mpr h')),
      hh',add_eq_app harg,sf_ot harg]
    exact ho

theorem exact (ha : Atomic M) (n : Nat) :
    evaluate (expand M (n+2)) = fs (evaluate M) (natT (offset ((valuation N).v r)+(n+1))) := by
  have hs := h.standard_step (n+2)
  rw [Weak.atomic_root (h.atomic ha (by omega)) hs.1 hs.2,Weak.atomic_root ha h.std.1 h.std.2]
  simpa [atLimit,a.start] using h.along a n (Nat.zero_le _) a.start

theorem covers (ha : Atomic M) (hc : cof (evaluate M) = .omega) : Remaining.At M := by
  have ho : isOT (evaluate M) = true := by
    rw [Weak.atomic_root ha h.std.1 h.std.2]
    simpa [atLimit,a.start] using a.good 0 (by omega)
  refine ⟨ho,fun i => ⟨i+2,le_rfl,?_⟩⟩
  rw [h.exact a ha]
  exact ⟨(Nested.increasing hc (by omega : i < offset ((valuation N).v r)+(i+1))).le,(Normal.omega_ot ho hc _).2⟩

#print axioms root
#print axioms exact
#print axioms covers
end Case
end Ytosk.Inverse.Ladder
