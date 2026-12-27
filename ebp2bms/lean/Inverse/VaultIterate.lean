import Inverse.VaultWrap

/-! # Two iterations of the same function with different starting points -/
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

namespace Diagonal
def matrix (k : Nat) (L : Segment) := Groups.chain k L ++ [(2,1,0)]
def term (k : Nat) (L : Segment) := wrap k L (Om one)
def seq (k : Nat) (L : Segment) := gam z (app (high L k 1) (psi (unit L) (Om one) z))
def copy (k : Nat) (L : Segment) (n : Nat) := (wrap k L)^[n] (psi z (high L k 1) z)
variable (d : Placed k L) (hk : 0 < k)

theorem copy_next (k n : Nat) (L : Segment) : copy k L (n+1) = wrap k L (copy k L n) :=
  Function.iterate_succ_apply' ..

theorem mono (k : Nat) (L : Segment) : StrictMono (wrap k L) :=
  fun _ _ h => Graft.wrap_lt _ (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h⟩))

theorem first_lt (k : Nat) (L : Segment) (x : T) :
    psi z (high L k 1) z < wrap k L x :=
  psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt_app_of (by simp)⟩)

theorem rise (k : Nat) (L : Segment) (n : Nat) : copy k L n < wrap k L (copy k L n) := by
  induction n with
  | zero => exact first_lt ..
  | succ n ih => rw [copy_next];exact mono k L ih

include d
theorem advance (n : Nat) : seq k L (n+1) = wrap k L (seq k L n) := by
  have hp : z < unit L := (z_lt_psi _ _ _).trans (d.arg_small.1.outer d.arg_small.2).pos
  rw [seq,gam,fs_app _ (by simp),fs,if_neg (by decide : Om one ≠ z),
    if_neg (by decide : ¬isSucc (Om one) = true),show cof (Om one) = .big z from rfl]
  simp only [show lt z (unit L) = true from hp,if_true]
  rfl

theorem limit (n : Nat) :
    cof (term k L) = .omega ∧ fs (term k L) (natT n) = seq k L (n+1) := by
  have hp : z < unit L := (z_lt_psi _ _ _).trans (d.arg_small.1.outer d.arg_small.2).pos
  have hn : app (high L k 1) (psi (unit L) (Om one) z) ≠ z :=
    fun h => by have := (app_eq_z h).2;contradiction
  have hc : cof (app (high L k 1) (psi (unit L) (Om one) z)) = .big z := by
    rw [cof_app _ (by simp)]
    exact cof_psi_pass (by decide) (by decide) hp
  refine ⟨?_,fs_psi_diag hn hc (lt_irrefl' _) n⟩
  rw [term,wrap,cof,if_neg hn,if_neg (by rw [not_succ_of_cof_big hc];decide),hc];rfl

theorem strict (n : Nat) : seq k L n < copy k L n ∧ copy k L n < seq k L (n+1) := by
  induction n with
  | zero =>
    rw [advance d]
    exact ⟨z_lt_psi _ _ _,first_lt ..⟩
  | succ n ih =>
    rw [advance d (n+1),advance d n,copy_next]
    exact ⟨mono k L ih.1,mono k L (by rw [← advance d];exact ih.2)⟩

include hk
theorem wrap_ot (hx : isOT (psi z b z) = true)
    (he : psi z b z < wrap k L (psi z b z)) :
    isOT (wrap k L (psi z b z)) = true := by
  have hp : z < unit L := (z_lt_psi _ _ _).trans (d.arg_small.1.outer d.arg_small.2).pos
  have ht : isOT (psi (unit L) (psi z b z) z) = true := by
    refine isOT_psi_iff.mpr ⟨(Layers.single d).1,hx,rfl,z_le _,?_⟩
    simp [comps,show lt z (unit L) = true from hp]
  have hb : psi (unit L) (psi z b z) z < high L k 1 := psi_lt_psi_z_iff.mpr (.inl (under d hk))
  have hh := large d
  have ho := isOT_app_of hh.mass.ot ht (fun q hq => by rw [List.mem_singleton.mp hq];exact hb.le)
  refine isOT_psi_iff.mpr ⟨rfl,ho,rfl,z_le _,?_⟩
  have hb' : b < app (high L k 1) (psi (unit L) (psi z b z) z) :=
    (psi_lt_psi_z_iff.mp he).resolve_left (lt_irrefl _) |>.2
  have hg : high L k 1 < app (high L k 1) (psi (unit L) (psi z b z) z) := lt_app_of (by simp)
  intro q hq
  rw [comps_app,List.mem_append] at hq
  rcases hq with hq|hq
  · exact (comps_lt hh.outer q hq).trans hg
  simp [comps,lt_z_false] at hq
  rcases hq with rfl|rfl|hq|hq
  · exact (psi_lt_psi_z_iff.mpr (.inl hp) : psi z b z < Om (unit L)).trans
      ((psi_lt_psi_z_iff.mpr (.inl (under d hk)) : Om (unit L) < high L k 1).trans hg)
  · exact hb'
  · exact (comps_lt hx _ hq).trans hb'
  apply lt_trans _ hg
  apply comps_lt hh.outer
  rw [high,at_one];exact sub_comps hq _

theorem copy_ot (n : Nat) : isOT (copy k L n) = true := by
  induction n with
  | zero => exact (large d).outer
  | succ n ih =>
    rw [copy_next]
    have hh := rise k L n
    cases n with
    | zero => exact wrap_ot d hk ih hh
    | succ n =>
      rw [copy_next] at ih hh ⊢
      exact wrap_ot d hk ih hh

#print axioms copy_ot
#print axioms strict
end Diagonal
end Ytosk.Inverse.Incline

