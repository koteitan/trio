import Inverse.VaultPivotAdvance

/-! # The substitution acts on a path with fixed indices -/
namespace Ytosk.Inverse.Pivot
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

namespace Trace
variable {a b c s t u v w μ : T} {π : Nat → Bool}

open Socket.Path (quiet safe spine)

variable {δ : Nat → Nat}

def edit (π : Nat → Bool) (ρ : Valn) (δ : Nat → Nat) (μ w s : T) (n : Nat) : Valn :=
  ⟨fun i => if π i then fsD (ρ.o i) (gamS μ w s (n+δ i)) else ρ.o i, ρ.v⟩

def link (M : Mat) (π : Nat → Bool) (δ : Nat → Nat) (ρ : Valn) (i : Nat) (μ w s a t : T) (L : List Nat) (j : Nat) :=
  quiet π L && π j && decide (col M j ≠ bump M i) && !(isUpg M j && topped M j) &&
    ((decide (δ i = δ j) && test μ w s a (sumN (L.map (cnt M ρ i))) (ρ.o j) t) ||
     (decide (δ i = δ j+1) && advance μ w s a (sumN (L.map (cnt M ρ i))) (ρ.o j) t))

def move (M : Mat) (π : Nat → Bool) (δ : Nat → Nat) (ρ : Valn) (i : Nat) (μ w s : T) :=
  match ρ.o i, (children M i).reverse with
  | psi a t z, j::L =>
    decide (a = ρ.v i) && isOT (psi a t z) && held μ w (psi a t z) &&
      decide (t ≠ z) && !(isSucc t) &&
      link M π δ ρ i μ w s a t L.reverse j
  | _, _ => false

def check (M : Mat) (π : Nat → Bool) (δ : Nat → Nat) (ρ : Valn) (μ w s : T) (i : Nat) :=
  safe M π i && (if π i then move M π δ ρ i μ w s else quiet π (children M i))


theorem same_v (h : safe M π i = true) : vRhs M (edit π ρ δ μ w s n) i = vRhs M ρ i := by
  apply vRhs_congr (by intros;rfl) (by intros;rfl)
  intro j hj _ _ he k hk
  have hh := List.all_eq_true.mp h j hj
  simp only [he,ne_eq,not_true_eq_false,decide_false,Bool.false_or] at hh
  have hg : π k = false := by simpa using List.all_eq_true.mp hh k hk
  simp [edit,hg]

theorem same_cnt {L : List Nat} (h : quiet π L = true) :
    L.map (cnt M (edit π ρ δ μ w s n) i) = L.map (cnt M ρ i) := by
  apply List.map_congr_left
  intro j hj
  have hj' : π j = false := by simpa using List.all_eq_true.mp h _ hj
  simp [cnt,edit,hj']

theorem linked {L : List Nat} (he : children M i = L ++ [j])
    (h : link M π δ ρ i μ w s a t L j = true) (ha : a = ρ.v i)
    (g : Start μ w s) (n : Nat)
    (hot : isOT (psi a (fsD t (gamS μ w s (n+δ i))) z) = true) :
    oRhs M (edit π ρ δ μ w s n) i = psi a (fsD t (gamS μ w s (n+δ i))) z := by
  simp only [link,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff] at h
  obtain ⟨⟨⟨⟨hq,hj⟩,hn⟩,hu⟩,ht⟩ := h
  have hc : cnt M (edit π ρ δ μ w s n) i j = fsD (ρ.o j) (gamS μ w s (n+δ j)) := by
    rw [cnt,if_neg hn,if_neg (fun h => hu (Bool.and_eq_true_iff.mpr h))]
    simp [edit,hj]
  unfold oRhs
  rw [he,List.map_append,List.map_singleton,hc,same_cnt hq,sumN_snoc]
  subst a
  rcases ht with ⟨hs,ht⟩|⟨hs,ht⟩
  · rw [hs] at hot ⊢;exact transport g ht _ hot
  rw [hs,← Nat.add_assoc] at hot ⊢
  exact transport_next g ht _ hot


#print axioms linked
end Trace
end Ytosk.Inverse.Pivot

