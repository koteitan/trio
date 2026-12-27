import Inverse.VaultSocketFrame

/-! # A moving path of child values inside the original valuation -/
namespace Ytosk.Inverse.Socket
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

namespace Path
variable {a b c s u v t w : T} {π : Nat → Bool}

def edit (π : Nat → Bool) (ρ : Valn) (b x : T) : Valn :=
  ⟨fun i => if i = 0 then psi z (fs b x) z else
      if π i then fs (ρ.o i) x else ρ.o i, ρ.v⟩

def quiet (π : Nat → Bool) (L : List Nat) := L.all fun i => !(π i)

def safe (M : Mat) (π : Nat → Bool) (i : Nat) :=
  (children M i).all fun j => decide (col M j ≠ bump M i) || quiet π (children M j)

def link (M : Mat) (π : Nat → Bool) (ρ : Valn) (i : Nat) (s a t : T) (L : List Nat) (j : Nat) :=
  quiet π L && π j && decide (col M j ≠ bump M i) && !(isUpg M j && topped M j) &&
    test s a (sumN (L.map (cnt M ρ i))) (ρ.o j) t

def move (M : Mat) (π : Nat → Bool) (ρ : Valn) (i : Nat) (s : T) :=
  match ρ.o i, (children M i).reverse with
  | psi a t z, j::L =>
    decide (a = ρ.v i) && (decide (i = 0) ||
      (isOT (psi a t z) && lt z a && decide (cof t = Cof.big z))) &&
      link M π ρ i s a t L.reverse j
  | _, _ => false

def check (M : Mat) (π : Nat → Bool) (ρ : Valn) (s : T) (i : Nat) :=
  safe M π i && (if π i then move M π ρ i s else quiet π (children M i))

theorem still (hi : 0 < i) (h : π i = false) :
    (edit π ρ b x).o i = ρ.o i := by simp [edit,hi.ne',h]

theorem same_v (h : safe M π i = true) :
    vRhs M (edit π ρ b x) i = vRhs M ρ i := by
  apply vRhs_congr (by intros;rfl) (by intros;rfl)
  intro j hj _ _ he k hk
  have hh := List.all_eq_true.mp h j hj
  simp only [he,ne_eq,not_true_eq_false,decide_false,Bool.false_or] at hh
  exact still (Nat.zero_lt_of_lt (mem_children hk).1) (by simpa using List.all_eq_true.mp hh k hk)

theorem same_cnt {L : List Nat} (h : quiet π L = true) (hl : ∀ j ∈ L, j ∈ children M i) :
    L.map (cnt M (edit π ρ b x) i) = L.map (cnt M ρ i) := by
  apply List.map_congr_left
  intro j hj
  have hj' : π j = false := by simpa using List.all_eq_true.mp h _ hj
  unfold cnt
  rw [still (Nat.zero_lt_of_lt (mem_children (hl _ hj)).1) hj']

theorem linked {L : List Nat} (he : children M i = L ++ [j])
    (h : link M π ρ i s a t L j = true) (ha : a = ρ.v i)
    (hx : isOT x = true) (hl : x < Om one) (hz : z < x) (hs : s ≤ x)
    (hot : isOT (psi a (fs t x) z) = true) :
    oRhs M (edit π ρ b x) i = psi a (fs t x) z := by
  simp only [link,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff] at h
  obtain ⟨⟨⟨⟨hq,hj⟩,hn⟩,hu⟩,ht⟩ := h
  have hj' : 0 < j := Nat.zero_lt_of_lt (mem_children (show j ∈ children M i by simp [he])).1
  have hc : cnt M (edit π ρ b x) i j = fs (ρ.o j) x := by
    rw [cnt,if_neg hn,if_neg (fun h => hu (Bool.and_eq_true_iff.mpr h))]
    simp [edit,hj'.ne',hj]
  unfold oRhs
  rw [he,List.map_append,List.map_singleton,hc,same_cnt hq (fun k hk => by simp [he,hk]),sumN_snoc]
  subst a
  exact transport ht hx hl hz hs hot

#print axioms linked
end Path
end Ytosk.Inverse.Socket

