import Inverse.VaultWeightedLink

/-! # Children at the junction and inside each copy -/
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

def extra (r L n : Nat) :=
  (List.range (n-1)).map (fun k => if k+2 < n then r+L else r+2*L)

def kids (M : Mat) (r L n i : Nat) :=
  if par M 0 r = some i then children M i ++ extra r L n else children (expand M 3) i

theorem extra_eq (n : Nat) : extra r L (n+2) = List.replicate n (r+L) ++ [r+2*L] := by
  rw [extra,show n+2-1 = n+1 by omega,List.range_succ,List.map_append,List.map_singleton,
    if_neg (lt_irrefl _)]
  have he (k : Nat) (hk : k ∈ List.range n) :
      (if k+2 < n+2 then r+L else r+2*L) = r+L :=
    if_pos (by have := List.mem_range.mp hk;omega)
  rw [List.map_congr_left he,List.map_const',List.length_range]

theorem both {A : Nat → Nat → Prop} {f g : Nat → Nat}
    (h : ∀ i ∈ l, A (f i) (g i)) : List.Forall₂ A (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons i l ih => exact .cons (h _ (by simp)) (ih (fun i hi => h _ (by simp [hi])))

theorem append {A : Nat → Nat → Prop} (h : ∀ i ∈ l, A i i)
    {l₁ l₂} (ht : List.Forall₂ A l₁ l₂) : List.Forall₂ A (l ++ l₁) (l ++ l₂) := by
  induction l with
  | nil => exact ht
  | cons i l ih => exact .cons (h _ (by simp)) (ih (fun i hi => h _ (by simp [hi])))

namespace Case
variable (h : Case M r L) (hn : 3 ≤ n)
include h hn

abbrev Related (M : Mat) (r L n c₀ m : Nat) :=
  Pair (copies M r L n) (copies M r L 3) (Link r L n c₀) m

theorem early (hi : i < r) (hj : j < r) : Related M r L n c₀ m i i j j := by
  have := h.pos
  refine ⟨.pre hj,?_,?_⟩
  · exact (counted_lt0 h.len h.pos h.par (by omega) h.inv.r0p h.inv.z2 h.e2 (by omega : 2 ≤ n) hi hj).trans
      (counted_lt0 h.len h.pos h.par (by omega) h.inv.r0p h.inv.z2 h.e2 (by decide : 2 ≤ 3) hi hj).symm
  unfold copies
  rw [col_pre0 h.len h.pos h.par (by omega) (by omega),col_pre0 h.len h.pos h.par (by omega) (by omega),
    bump_pre0 h.len h.pos h.par (by omega) (by omega),bump_pre0 h.len h.pos h.par (by omega) (by omega)]

theorem original (hi : i < r) : Related M r L n c₀ m i i r r := by
  have := h.pos
  refine ⟨?_,(h.first (by omega : 2 ≤ n) hi).trans (h.first (by decide : 2 ≤ 3) hi).symm,?_⟩
  · simpa using (Link.copy (r:=r) (n:=n) (c₀:=c₀) (m:=m) (by omega : 0 < n)
      (by decide : 0 < 3) h.pos (.inr (by omega)))
  unfold copies
  rw [col_pre0 h.len h.pos h.par (by omega) (by omega),col_pre0 h.len h.pos h.par (by omega) (by omega),
    bump_pre0 h.len h.pos h.par (by omega) (by omega),bump_pre0 h.len h.pos h.par (by omega) (by omega)]

theorem repeated (hi : i < r) (hk : k+1 < n) (hj : j+1 < 3)
    (he : Near n c₀ m (k+1) (j+1)) :
    Related M r L n c₀ m i i (r+(k+1)*L) (r+(j+1)*L) := by
  have := h.pos
  refine ⟨?_,(h.other (by omega : 2 ≤ n) hi hk).trans (h.other (by decide : 2 ≤ 3) hi hj).symm,?_⟩
  · simpa using (Link.copy (r:=r) hk hj h.pos he)
  unfold copies
  rw [col_root0 h.len h.pos h.par (by omega) hk,col_root0 h.len h.pos h.par (by omega) hj,
    bump_pre0 h.len h.pos h.par (by omega) (by omega),bump_pre0 h.len h.pos h.par (by omega) (by omega)]

theorem earlier (hi : i < r) :
    List.Forall₂ (Related M r L n c₀ m i i) (children (copies M r L n) i) (kids M r L n i) := by
  rw [kids,h.step]
  split
  · rename_i hg
    rw [copies,children_g0 h.len h.pos h.par (by omega) hg]
    apply append
    · intro j hj
      rcases (children_g_le h.len h.pos h.par hg hj).eq_or_lt with rfl|hh
      · exact h.original hn hi
      exact h.early hn hi hh
    unfold extra
    apply both
    intro k hk
    have := List.mem_range.mp hk
    split
    · simpa using h.repeated hn (c₀:=c₀) (m:=m) hi (by omega : k+1 < n)
        (by decide : 0+1 < 3) (.inr (by omega))
    exact h.repeated hn hi (by omega : k+1 < n) (by decide : 1+1 < 3) (.inr (by omega))
  next hg =>
    rw [copies,copies,children_pre0 h.len h.pos h.par (by omega) hi hg,
      children_pre0 h.len h.pos h.par (by omega) hi hg]
    simpa using append (l:=children M i) (A:=Related M r L n c₀ m i i)
      (fun j hj => h.early hn hi (children_lt_r h.len h.pos h.par hi hg hj)) .nil

theorem children_eq (hl : Link r L n c₀ m i j) :
    List.Forall₂ (Related M r L n c₀ m i j) (children (copies M r L n) i) (kids M r L n j) := by
  cases hl with
  | pre hi => exact h.earlier hn hi
  | @copy k j q hk hj hq he =>
    have hg : Ytosk.par M 0 r ≠ some (r+(j*L+q)) := fun he => by have := par_lt _ _ _ _ he;omega
    rw [kids,if_neg hg,h.step,copies,copies,children_copy0 h.len h.pos h.par (by omega) hk hq,
      children_copy0 h.len h.pos h.par (by omega) hj hq]
    apply both
    intro i hi
    obtain ⟨hc,hb⟩ := List.mem_filter.mp hi
    have hi' := of_decide_eq_true hb
    have hx := (mem_children hc).1
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (by omega : r ≤ i)
    have ha : a < L := by omega
    rw [shk_B,shk_B]
    refine ⟨.copy hk hj ha he,?_,?_⟩
    · exact (counted_copy0 h.len h.pos h.par (by omega) h.inv.r0p h.inv.z2 h.e2 hk hq ha
        (by omega)).trans (counted_copy0 h.len h.pos h.par (by omega) h.inv.r0p h.inv.z2 h.e2
          hj hq ha (by omega)).symm
    unfold copies
    rw [col_copy0 h.len hk ha,col_copy0 h.len hj ha,bump_copy0 h.len (by omega) hk hq,
      bump_copy0 h.len (by omega) hj hq]

#print axioms children_eq
end Case
end Weighted
end Ytosk.Inverse.Horizontal
