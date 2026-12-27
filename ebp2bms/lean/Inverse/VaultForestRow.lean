import Inverse.VaultForestBlock

/-! # Repeating a tag together with a general forest -/
namespace Ytosk.Inverse.Incline
open T Relation Groups Forest
open Third (offset span)
open Layers (start unit start_succ increasing start_zero)
open Principal (standard)
variable {M N : Mat} {k m j q i p t a r : Nat} {L : List (Mat × T)} {ρ : Valn}
open Markers
open Layers (high high_gt high_ot high_fixed)

open Levels (idx)
open Normal (small_node omega_psi)
variable {x y b : T}

open Woods (list mem sorted)

open Vault.Tags (tile tape Segment Child)
variable {P Q R : Mat} {s : Nat}

open BMRank (rank Correct)
open Stack (Tree Roots)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {D E B : trio.State} {n : Nat}

namespace Projection
variable (d : Placed k L)

variable (hs : standard (Horizontal.matrix k L)) (ht : Tree M x) (hm : M ≠ [])

theorem atomic (he : N = base k ++ row L M n) (hf : Badge.Floor 2 (pieces L ++ liftBy 2 M)) :
    Atomic N := by
  have hl : Badge.Floor 1 (row L M n) := by
    clear he
    induction n with
    | zero => intro i hi;contradiction
    | succ n ih =>
      rw [row_succ]
      refine Canopy.floor_app (A:=block L M) ?_ ih
      rintro (_|i) hi
      · exact le_rfl
      exact le_trans (by decide : 1 ≤ 2) (hf (i:=i) (Nat.lt_of_succ_lt_succ hi))
  refine ⟨List.length_pos_iff.mp (by rw [he,List.length_append,size_base];unfold span;omega),?_⟩
  intro i hp hi
  rw [he] at hi ⊢
  rcases lt_or_ge i (base k).length with hj|hj
  · rw [← entry_take _ _ hj,List.take_left];rw [size_base] at hj;exact Mlen_e0_pos hj hp
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Blocks.ent_right];apply hl
  rw [List.length_append] at hi;omega

include d ht hm
theorem read (he : N = P ++ row L M n) (hc : Cons N ρ) (ha : Atomic N) (hp : 0 < P.length)
    (h₀ : col N 0 = (0,0,0)) (hv : ρ.v 0 = z) (ho : isOT (psi (unit L) x z) = true) :
    (list N 0 P.length N.length).map (cnt N ρ 0) = List.replicate n (psi (unit L) x z) := by
  induction n generalizing P with
  | zero =>
    have h : N.length = P.length := by rw [he];simp [row]
    have hh : list N 0 P.length N.length = [] :=
      List.eq_nil_iff_forall_not_mem.mpr (by intro i hi;have := (mem.mp hi).2;omega)
    rw [hh];rfl
  | succ n ih =>
    rw [row_succ,← List.append_assoc] at he
    obtain ⟨_,h₁,h₂⟩ := single he d ht hm hc ha hp h₀ hv ho
    rw [h₂,List.map_cons,h₁,ih he (by rw [List.length_append];omega),List.replicate_succ]

include hs
theorem repeated (he : N = base k ++ row L M (n+1)) (hn : standard N)
    (ho : isOT (psi (unit L) x z) = true)
    (hot : isOT (psi z (app (headT k L) (mulT (psi (unit L) x z) (n+1))) z) = true) :
    evaluate N = psi z (app (headT k L) (mulT (psi (unit L) x z) (n+1))) z := by
  have ha := atomic he (floor d hs ht)
  have hc := consistent hn.1 hn.2
  have hp : 0 < (base k).length := by rw [size_base];unfold span;omega
  have hh := he
  rw [row_succ,← List.append_assoc] at hh
  have hi : Initial N k := start_at (Q:=liftBy 2 M ++ row L M n) (L:=L) ha
    (by rw [hh,block,split];simp only [List.append_assoc])
  have hv := hi.zero hc
  have hu := (single hh d ht hm hc ha hp hi.head hv ho).1
  rw [size_base] at hu
  have hx := read d ht hm he hc ha hp hi.head hv ho
  rw [← summands_mulT_eq (x:=psi (unit L) x z) ⟨_,_,rfl⟩] at hx
  apply evaluate_of ha hn hot
  have hb : sumN ((children (base k) 0).map (cnt N (valuation N) 0)) = headT k L := by
    rw [headT]
    split
    · subst k;rfl
    exact hi.leading d (by omega) hc hu
  rw [Snoc.arg,hi.split_children,← size_base,List.map_append,hx,← hb]
  exact Graft.fold (by rw [hb];exact isOT_arg hot)

theorem insert (he : N = Groups.chain k L ++ liftBy 2 M) (hn : standard N)
    (ho : isOT (outer k L x) = true) : evaluate N = outer k L x := by
  have ho' : isOT (psi (unit L) x z) = true := isOT_app_right (isOT_arg ho)
  have hh : mulT (psi (unit L) x z) 1 = psi (unit L) x z := by simp [mulT]
  have h := repeated d hs ht hm (n:=0) (by rw [he,split,List.append_assoc,row_succ,
    show row L M 0 = [] from rfl,List.append_nil];rfl : N = _) hn ho' (by rw [hh];exact ho)
  rw [hh] at h;exact h

#print axioms repeated
#print axioms insert
end Projection
end Ytosk.Inverse.Incline
