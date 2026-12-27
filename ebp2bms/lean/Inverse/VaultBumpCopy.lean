import Inverse.VaultBumps

/-! # Each repeated leaf contributes one to the exponent and zero to the sum -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Bumps
open Socket.Path (quiet spine safe)


structure Base (M : Mat) (r g j : Nat) (π : Nat → Bool) : Prop extends Case M r 1 where
  higher : 0 < j
  bound : j ≤ g
  parent : Ytosk.par M 0 r = some g
  first : entry M 1 g ≠ 0
  second : entry M 2 g ≠ 0
  bumpAt : col M r = bump M g
  only : Ytosk.children M g = [r]
  leaf : Ytosk.children M r = [r+1]
  fixed : steady M π j = true
  tail : ∀ i, j ≤ i → i < M.length → π i = true

theorem ones (n : Nat) :
    sumN (one :: List.replicate n one) = natT (n+1) := by
  rw [← List.replicate_succ,sumN_replicate (by exact ⟨rfl,z,z,rfl⟩)]
  have hh (k) : mulT one k = natT k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [mulT,ih];rfl
  exact hh _

theorem zeros (n : Nat) : sumN (List.replicate n z) = z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show List.replicate (n+1) z = List.replicate n z ++ [z] from
      List.replicate_add (a:=z) (m:=n) (n:=1),sumN_snoc,ih];rfl

namespace Base
variable (h : Base M r g j π) (hn : 2 ≤ n)
include h

theorem lt : g < r := par_lt _ _ _ _ h.parent

theorem lower : j < r := h.bound.trans_lt h.lt

include hn
theorem subscript (hi : i < j) : (valuation (copies M r 1 n)).v i = (valuation M).v i := by
  have hl := h.len
  have hg := h.lower
  rw [(h.values hn _ (h.inside (hi.trans hg))).2 (fun h' =>
    Bool.false_ne_true ((support h.fixed h.tail (by omega) h'.2 (by omega)).1 hi))]
  exact tau_v_lt (hi.trans hg)

theorem branch (hi : i < j) (hq : π i = false) :
    (valuation (copies M r 1 n)).o i = (valuation M).o i := by
  have hl := h.len
  have hg := h.lower
  rw [(h.values hn _ (h.inside (hi.trans hg))).1 (fun h' =>
    Bool.false_ne_true (hq.symm.trans ((support h.fixed h.tail (by omega) h'.2 (by omega)).2 rfl)))]
  exact tau_o_lt (hi.trans hg)

theorem col_eq (hk : k < n) : col (copies M r 1 n) (r+k*1) = bump (copies M r 1 n) g := by
  have hg := h.lt
  rw [copies,col_root0 h.len h.pos h.par (by omega) hk,
    bump_pre0 h.len h.pos h.par (by omega) (by omega),h.bumpAt]

theorem kids : Ytosk.children (copies M r 1 n) g = (List.range n).map (fun i => r+i*1) :=
  h.children hn (K:=[]) h.parent h.only

theorem exponent (σ : Valn) :
    sumN (one :: (Ytosk.children (copies M r 1 n) g).map (bumpTerm (copies M r 1 n) σ g)) =
      natT (n+1) := by
  have hf (k) (hk : k ∈ List.range n) : bumpTerm (copies M r 1 n) σ g (r+k*1) = one := by
    have ht := List.mem_range.mp hk
    have hc := children_copy0 h.len h.pos h.par (by omega : 1 ≤ n) ht (by decide : 0 < 1)
    simp [h.leaf] at hc
    rw [bumpTerm,if_pos (h.col_eq hn ht),copies,Nat.mul_one,hc]
    rfl
  rw [h.kids hn,List.map_map,Function.comp_def,List.map_congr_left hf,List.map_const',
    List.length_range,ones]

theorem sum_zero (σ : Valn) :
    sumN ((Ytosk.children (copies M r 1 n) g).map (cnt (copies M r 1 n) σ g)) = z := by
  have hf (k) (hk : k ∈ List.range n) : cnt (copies M r 1 n) σ g (r+k*1) = z := by
    rw [cnt,if_pos (h.col_eq hn (List.mem_range.mp hk))]
  rw [h.kids hn,List.map_map,Function.comp_def,List.map_congr_left hf,List.map_const',
    List.length_range,zeros]

end Base

structure Route (M : Mat) (r g : Nat) (π : Nat → Bool) : Prop extends Base M r g g π where
  start : π 0 = true
  goal : (valuation M).o g = top (prefixOf (vOpt (valuation M) (Ytosk.par M 1 g)))
  drop : head (split (vOpt (valuation M) (Ytosk.par M 1 g)) limit).2 < psi z (natT 3) z
  rows : (List.range g).all (check M g π (valuation M)) = true

namespace Route
variable (h : Route M r g π) (hn : 2 ≤ n)
include h

include hn
theorem output :
    (valuation (copies M r 1 n)).o g = fs ((valuation M).o g) (natT (n+1)) := by
  have hs := h.standard_step n
  have hg := h.lt
  have hl := h.len
  have hc := consistent hs.1 hs.2 g (h.inside hg)
  have ho := h.good.ot_o g (by omega)
  have he : vOpt (valuation (copies M r 1 n)) (Ytosk.par M 1 g) =
      vOpt (valuation M) (Ytosk.par M 1 g) := by
    cases hh : Ytosk.par M 1 g with
    | none => rfl
    | some j => exact h.subscript hn (par_lt _ _ _ _ hh)
  rw [h.goal] at ho ⊢
  rw [hc.1,oRhs,h.sum_zero hn,hc.2,vRhs]
  have hh (y) : entry (copies M r 1 n) y g = entry M y g :=
    entry_pre0 h.len (by omega) y (by omega)
  have hp : Ytosk.par (copies M r 1 n) 1 g = Ytosk.par M 1 g :=
    par1_pre0 h.len h.pos h.par (by omega) hg
  rw [hh,if_neg h.first,hh,if_neg h.second,hp,he,h.exponent hn]
  exact compute ho h.drop hn

#print axioms output
end Route

end Bumps
end Ytosk.Inverse.Horizontal
