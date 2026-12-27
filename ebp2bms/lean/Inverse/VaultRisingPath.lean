import Inverse.VaultRisingPass

/-! # Validity at every column on the path of the variable input -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Rising
open Ladder (base offset suffix)
open Horizontal.Short (Band Between)

open Socket.Path (spine quiet)
variable {K : List Nat}

def left (P : Mat) (i : Nat) (K : List Nat) := K.map (cnt P (valuation P) i)
def endpoint (P : Mat) (p : Nat) (K : List Nat) :=
  quiet (spine P) K && decide (∀ j ∈ K, j < p)

def ready (P : Mat) (p i j : Nat) (K : List Nat) (w : T) :=
  let l := nzs (left P i K)
  endpoint P p K && isOT ((valuation P).v i) &&
    decide (col P j ≠ bump P i) && !(isUpg P j && topped P j) &&
    decide (l.Pairwise (fun a b => b ≤ a)) && decide (∀ q ∈ l, w ≤ q)

def test (P : Mat) (p r : Nat) (ρ : Valn) (v b : T) (i : Nat) :=
  let a := (valuation P).v i
  if spine P i then
    match (children P i).reverse with
    | [] => false
    | j :: K =>
      let x := sumN (left P i K.reverse)
      if i = r then
        decide (j = p) && ready P p i j K.reverse (Om (index v)) &&
          first v b a x (ρ.o i)
      else
        decide (j < p) && spine P j && ready P p i j K.reverse (ρ.o j) &&
          pass v b a x (ρ.o i) ((valuation P).v j) (ρ.o j)
  else endpoint P p (children P i) && valid P (valuation P) i

structure Path (P : Mat) (p r : Nat) (ρ : Valn) (v b c : T) : Prop where
  std : standard P
  len : P.length = p+1
  zero : entry P 2 p = 0
  fixed : Horizontal.fixed P (spine P) = true
  end_at : spine P p = true
  root : spine P 0 = true
  mid : spine P r = true
  sub : (valuation P).v r = v
  goal : ρ.o r = Full v b v
  data : Data v b c
  rows : (List.range p).all (test P p r ρ v b) = true

namespace Path
variable (h : Path P p r ρ v b c) (hc : Socket.Partial P p σ)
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

theorem row (hi : i < p) (hk : children P i = K ++ [j]) (hr : ready P p i j K w = true)
    (hl : σ.o j < w)
    (hh : Holds v b c n ((valuation P).v i) (ρ.o i)
      (sf (psi ((valuation P).v i) (sf (add (sumN (left P i K)) (σ.o j))) z))) :
    Holds v b c n ((valuation P).v i) (ρ.o i) (σ.o i) ∧ ValidAt P σ i := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff] at hr
  obtain ⟨⟨⟨⟨⟨he,hv⟩,hb⟩,hu⟩,hd⟩,hm⟩ := hr
  have hm' : (children P i).map (cnt P σ i) = left P i K ++ [σ.o j] := by
    rw [hk,List.map_append,List.map_singleton,h.left_eq hc he,cnt,if_neg hb,
      if_neg (fun h' => hu (Bool.and_eq_true_iff.mpr h'))]
  have ho : σ.o i = sf (psi ((valuation P).v i) (sf (add (sumN (left P i K)) (σ.o j))) z) := by
    rw [(hc i hi).1,oRhs,(h.fixed_at hc hi).1,hm',sumN_snoc]
  rw [← ho] at hh
  refine ⟨hh,hh.band.ot,by rw [(h.fixed_at hc hi).1];exact hv,?_⟩
  rw [cvals,hm',nzs,List.filter_append,List.pairwise_append]
  refine ⟨hd,List.Pairwise.filter _ (List.pairwise_singleton _ _),?_⟩
  intro q hq y hy
  rw [List.mem_singleton.mp (List.mem_filter.mp hy).1]
  exact hl.le.trans (hm _ hq)

theorem along (hx : σ.o p = input v b c n) (hi : i < p) (hπ : spine P i = true) :
    Holds v b c n ((valuation P).v i) (ρ.o i) (σ.o i) ∧ ValidAt P σ i := by
  suffices ∀ m i, p-i ≤ m → i < p → spine P i = true →
      Holds v b c n ((valuation P).v i) (ρ.o i) (σ.o i) ∧ ValidAt P σ i from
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
    split at hh
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
      obtain ⟨⟨rfl,hr⟩,hs⟩ := hh
      obtain ⟨hl,ht⟩ := first_of h.data hs n
      rw [← hx] at hl ht
      exact h.row hc hi hk hr hl ht
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
    obtain ⟨⟨⟨hj,hj'⟩,hr⟩,hs⟩ := hh
    have hlt := (mem_children (show j ∈ children P i by simp [hk])).1
    have hy : ∃ d m, σ.o j = psi d m z := by
      rw [(hc j hj).1,oRhs,sf,sf,add_z_right,sp_eq_spArg]
      exact ⟨_,_,rfl⟩
    obtain ⟨hl,ht⟩ := pass_of h.data hs (ih j (by omega) hj hj').1 hy
    exact h.row hc hi hk hr hl ht

theorem front_valid (hx : σ.o p = input v b c n) (hi : i < p) : ValidAt P σ i := by
  cases he : spine P i with
  | false => exact h.side hc hi he
  | true => exact (h.along hc hx hi he).2

theorem live (hx : σ.o p = input v b c n) (hr : r < p) : σ.o r = Live v b c v n := by
  have hh := (h.along hc hx hr h.mid).1
  rw [h.sub] at hh
  exact hh.same h.goal

#print axioms along
#print axioms live
end Path
end Rising
end Ytosk.Inverse.ThirdRow
