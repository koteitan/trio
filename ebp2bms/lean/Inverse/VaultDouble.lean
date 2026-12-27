import Inverse.VaultDepth

/-! # Two consecutive depths in a single fundamental sequence -/
namespace Ytosk.Inverse.Vault
open T Forest Graft Levels Arbor
open Normal (block feed omega_ot omega_psi many)
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (Front initial)
open Inlay.Sub.Front (Supports Covered)
open Spire (Prefix)
variable {d r e k n : Nat} {a x y v b w u t : T} {A B C L R M N P Q : Mat} {D : trio.State}
open Crown (Known known_ind)
open Spire (Scope)
variable {c : Scope d} {a' : Tier d}

open Groups (lift_shift)

namespace Pocket
variable {W : Room}
set_option maxHeartbeats 3500000


variable {S U : Nat → Mat} {F : T → T}
open Panel (Stable)
open Row (times panel_pre)


open Entry (under around join)
open Normal (small_app small_node)
variable {V : Nat → Mat}

namespace Double
variable (h : Stable S u) (g : Solid U v)


def part (S U : Nat → Mat) (d : Nat) := panel d (attach S U d)
def more (U : Nat → Mat) (d : Nat) := U d ++ [(d+1,2,0)]
def top (u v : T) := app u (node 1 (app v (Om two)))
def series (u v : T) (n : Nat) :=
  (fun y => node 0 (amount (around u v y)))^[n] z

theorem parent0 (P : Mat) (hw : Badge.Floor (d+1) L) (r : Nat) :
    par (P ++ (d,r,0)::L ++ [(d+1,2,0)]) 0 (P ++ (d,r,0)::L).length = some P.length := by

  let R := P ++ (d,r,0)::L
  let N := R ++ [(d+1,2,0)]
  have hc : col N R.length = (d+1,2,0) := Blocks.col_right _ [(d+1,2,0)] 0
  have hl : P.length < R.length := by simp [R]
  have hv : col N P.length = (d,r,0) := by
    rw [← col_take _ hl,show N.take R.length = R from List.take_left]
    exact Blocks.col_right _ ((d,r,0)::L) 0
  have hp : par N 0 R.length = some P.length := by
    rw [par0_spec,e0_of_col hc,e0_of_col hv]
    refine ⟨hl,Nat.lt_succ_self _,?_⟩
    intro i hi hi'
    rw [← entry_take _ _ hi',show N.take R.length = R from List.take_left]
    have he : R = (P ++ [(d,r,0)]) ++ L := by simp [R]
    rw [he] at hi' ⊢
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show (P ++ [(d,r,0)]).length ≤ i by simp;omega)
    simp only [List.length_append] at hi'
    rw [← show ix (P++[(d,r,0)]) k = ((P++[(d,r,0)]) : Mat).length+k from rfl,ex0 (by omega : k < L.length)]
    exact hw (by omega)

  exact hp

theorem expand2 (P : Mat) (hl : Badge.Floor (d+1) L) (hr : Badge.Floor (d+2) R) (n : Nat) :
    expand (P ++ (d,1,0)::(L ++ (d+1,2,0)::R) ++ [(d+2,2,0)]) n =
    P ++ copies ((d,1,0)::(L ++ (d+1,2,0)::R)) 2 n := by
  let C := (d,1,0)::(L ++ (d+1,2,0)::R)
  let A := P ++ (d,1,0)::L
  let B := P ++ C
  let N := B ++ [(d+2,2,0)]
  have he : B = A ++ (d+1,2,0)::R := by simp [B,A,C]
  have hc : col N B.length = (d+2,2,0) := Blocks.col_right _ [(d+2,2,0)] 0
  have hv : col B A.length = (d+1,2,0) := by rw [he];exact Blocks.col_right _ ((d+1,2,0)::R) 0
  have hl₁ : A.length < B.length := by rw [he];simp
  have hl₂ : P.length < A.length := by simp [A]
  have hp : par N 0 B.length = some A.length := by unfold N;rw [he];exact parent0 A hr 2
  have hh : par N 0 A.length = some P.length := by
    rw [← par_take _ _ _ hl₁,show N.take B.length = B from List.take_left]
    have he' : B.take (A.length+1) = A ++ [(d+1,2,0)] := by rw [he,List.take_append];simp
    rw [← par_take _ _ _ (Nat.lt_succ_self _),he']
    exact parent0 P hl 1
  have hz : col N A.length = (d+1,2,0) := by
    rw [← col_take _ hl₁,show N.take B.length = B from List.take_left,hv]
  have ht : col N P.length = (d,1,0) := by
    rw [← col_take _ (hl₂.trans hl₁),show N.take B.length = B from List.take_left,
      ← col_take _ hl₂,he, List.take_left]
    exact Blocks.col_right _ ((d,1,0)::L) 0
  have hp' : par N 1 B.length = some P.length := by
    have he' : B.length+1 = (B.length-1)+1+1 := by omega
    rw [par,hp,he',climb,if_neg (by rw [e1_of_col hz,e1_of_col hc];decide),
      hh,climb,if_pos (by rw [e1_of_col ht,e1_of_col hc];decide)]
  have hw := Badge.expand_copy (k:=d) (r:=0) (d:=d+2) (C:=C) ⟨by simp [C],rfl⟩ P hp' n
  rw [show d+2-d = 2 by omega] at hw
  exact hw

include h g in
theorem expansion (P : Mat) (d n : Nat) :
    expand (P ++ part S (more U) d) n = P ++ copies (part S U d) 2 n := by
  have hw := expand2 P (Canopy.floor_app (Canopy.piece_floor (d+1) 1 Canopy.roof_tree)
    (h.row.pre d).floor) (g.entry.pre (d+1)).floor n
  simpa [part,panel,attach,cell,more,fixed,shell,block,List.append_assoc] using hw

#print axioms expansion
end Double
end Pocket
end Ytosk.Inverse.Vault
