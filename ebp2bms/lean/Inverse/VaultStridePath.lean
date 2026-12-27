import Inverse.VaultStrideFrame

/-! # Reading exact fundamental sequences along the path to any designated leaf -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Stride
open Normal (omega_psi omega_ot)

open Socket.Path (spine quiet)
open Rising (endpoint ready left)
variable {K : List Nat}

def test (P : Mat) (p : Nat) (ρ : Valn) (k i : Nat) :=
  if spine P i then
    match (children P i).reverse with
    | [] => false
    | j :: K =>
      decide (j ≤ p) && spine P j && ready P p i j K.reverse (ρ.o j) &&
        decide (cof (ρ.o i) = Cof.omega) &&
        pass ((valuation P).v i) (sumN (left P i K.reverse)) (ρ.o j) (ρ.o i) k
  else endpoint P p (children P i) && valid P (valuation P) i

structure Path (P : Mat) (p : Nat) (ρ : Valn) (k : Nat) : Prop where
  std : standard P
  len : P.length = p+1
  zero : entry P 2 p = 0
  fixed : Horizontal.fixed P (spine P) = true
  end_at : spine P p = true
  pos : 1 ≤ k
  rows : (List.range p).all (test P p ρ k) = true

namespace Path
variable (h : Path P p ρ k) (hc : Socket.Partial P p σ)
include h hc

theorem fixed_at (hi : i < p) :
    σ.v i = (valuation P).v i ∧ (spine P i = false → σ.o i = (valuation P).o i) :=
  Ladder.frozen h.std h.len h.zero h.fixed h.end_at hc hi

theorem left_eq (he : endpoint P p K = true) : K.map (cnt P σ i) = left P i K := by
  simp only [endpoint,quiet,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true'] at he
  apply List.map_congr_left
  intro j hj
  simp [cnt,(h.fixed_at hc (he.2 j hj)).2 (he.1 j hj)]

theorem side (hi : i < p) (he : spine P i = false) : ValidAt P σ i := by
  have hh := List.all_eq_true.mp h.rows i (List.mem_range.mpr hi)
  simp only [test,he,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,valid_iff] at hh
  rw [ValidAt,cvals,h.left_eq hc hh.1,(h.fixed_at hc hi).1,(h.fixed_at hc hi).2 he]
  exact hh.2

theorem row (hi : i < p) (hk : children P i = K ++ [j]) (hr : ready P p i j K (ρ.o j) = true)
    (hc' : cof (ρ.o i) = .omega)
    (he : pass ((valuation P).v i) (sumN (left P i K)) (ρ.o j) (ρ.o i) k = true)
    (hn : k ≤ n) (hj : σ.o j = fs (ρ.o j) (natT n)) :
    σ.o i = fs (ρ.o i) (natT n) ∧ ValidAt P σ i := by
  obtain ⟨hl,hh⟩ := through he h.pos hn
  rw [← hj] at hl hh
  have hot : isOT (ρ.o i) = true := by
    simp only [pass,Bool.and_eq_true] at he
    exact he.1.1.1
  simp only [Rising.ready,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff] at hr
  obtain ⟨⟨⟨⟨⟨he,hv⟩,hb⟩,hu⟩,hd⟩,hm⟩ := hr
  have hm' : (children P i).map (cnt P σ i) = left P i K ++ [σ.o j] := by
    rw [hk,List.map_append,List.map_singleton,h.left_eq hc he,cnt,if_neg hb,
      if_neg (fun h' => hu (Bool.and_eq_true_iff.mpr h'))]
  have ho : σ.o i = sf (psi ((valuation P).v i) (sf (add (sumN (left P i K)) (σ.o j))) z) := by
    rw [(hc i hi).1,oRhs,(h.fixed_at hc hi).1,hm',sumN_snoc]
  rw [← ho] at hh
  refine ⟨hh,by rw [hh];exact (omega_ot hot hc' n).1,by rw [(h.fixed_at hc hi).1];exact hv,?_⟩
  rw [cvals,hm',nzs,List.filter_append,List.pairwise_append]
  refine ⟨hd,List.Pairwise.filter _ (List.pairwise_singleton _ _),?_⟩
  intro q hq y hy
  rw [List.mem_singleton.mp (List.mem_filter.mp hy).1]
  exact hl.le.trans (hm _ hq)

theorem along (hn : k ≤ n) (hx : σ.o p = fs (ρ.o p) (natT n))
    (hi : i < p) (hπ : spine P i = true) :
    σ.o i = fs (ρ.o i) (natT n) ∧ ValidAt P σ i := by
  suffices ∀ m i, p-i ≤ m → i < p → spine P i = true →
      σ.o i = fs (ρ.o i) (natT n) ∧ ValidAt P σ i from
    this _ i le_rfl hi hπ
  intro m
  induction m with
  | zero => intros;omega
  | succ m ih =>
    intro i hm hi hπ
    have hh := List.all_eq_true.mp h.rows i (List.mem_range.mpr hi)
    simp only [test,if_pos hπ] at hh
    split at hh
    · contradiction
    rename_i j K he
    have hk : children P i = K.reverse ++ [j] := by simpa using congrArg List.reverse he
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
    obtain ⟨⟨⟨⟨hj,hj'⟩,hr⟩,hf⟩,hs⟩ := hh
    have hlt := (mem_children (show j ∈ children P i by simp [hk])).1
    refine h.row hc hi hk hr hf hs hn ?_
    rcases hj.eq_or_lt with rfl|hl
    · exact hx
    exact (ih j (by omega) hl hj').1

theorem front_valid (hn : k ≤ n) (hx : σ.o p = fs (ρ.o p) (natT n)) (hi : i < p) :
    ValidAt P σ i := by
  cases he : spine P i with
  | false => exact h.side hc hi he
  | true => exact (h.along hc hn hx hi he).2

#print axioms along
end Path

end Stride
end Ytosk.Inverse.ThirdRow
