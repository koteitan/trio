import Inverse.VaultDouble

/-! # Matched stages of the double iteration -/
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


def stage (S U : Nat → Mat) : Nat → Nat → Mat
  | 0 => attach S U
  | n+1 => attach S (join U (fun i => panel (i+1) (stage S U n (i+1))))

include h g in
theorem stable (hv : v < Lift.W) (n : Nat) :
    Stable (stage S U n) (around u v (series u v n)) := by
  induction n with
  | zero =>
    change Stable (attach S U) (app u (node 1 (app v z)))
    rw [app_z_right]
    exact g.insert h
  | succ n ih =>
    rw [stage,series,Function.iterate_succ_apply']
    exact (solid_panel ih g hv).insert h

include h g in
theorem step (d n : Nat) :
    copies (part S U d) 2 (n+1) = panel d (stage S U n d) := by
  have ha := (g.insert h).row
  induction n generalizing d with
  | zero => rw [Normal.next_copy,stage];simp [copies,lift_nil,part]
  | succ n ih =>
    have hl : liftBy 2 (part S U d) = part S U (d+2) := by
      have he := ha.shift_panel (d+1)
      rw [← ha.shift_panel d] at he
      unfold part
      rw [← he]
      simp [lift_shift,TRIO.shiftr01,Function.comp_def,Nat.add_assoc]
    rw [Normal.next_copy]
    have he : liftBy 2 (copies (part S U d) 2 (n+1)) = copies (part S U (d+2)) 2 (n+1) := by
      rw [← hl]
      simp [copies,lift_shift,TRIO.shiftr01,List.map_flatMap,Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    rw [he,ih,stage]
    simp [part,panel,attach,cell,join,List.append_assoc]

theorem arg_cof (u v : T) : cof (amount (top u v)) = .big one := by
  have hn : app v (Om two) ≠ z := fun e => (by decide : Om two ≠ z) (app_eq_z e).2
  have hc : cof (app v (Om two)) = .big one := by rw [cof_app _ (by decide)];rfl
  rw [amount,top,← app_assoc,cof_app _ (by simp [node])]
  exact cof_psi_pass hn hc (by decide : one < idx 1)

theorem arg_fs (u v x : T) :
    fs (amount (top u v)) x = amount (around u v x) := by
  have hn : app v (Om two) ≠ z := fun e => (by decide : Om two ≠ z) (app_eq_z e).2
  have hc : cof (app v (Om two)) = .big one := by rw [cof_app _ (by decide)];rfl
  rw [amount,top,← app_assoc,fs_app _ (by simp [node]),node,fs,if_neg hn,
    if_neg (by rw [not_succ_of_cof_big hc];decide),hc]
  simp only [show lt one (idx 1) = true from rfl,if_true]
  rw [fs_app _ (by decide : Om two ≠ z),app_assoc];rfl

theorem gamma (u v : T) (n : Nat) : gam one (amount (top u v)) n = series u v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gam,ih,arg_fs,series,series,Function.iterate_succ_apply'];rfl

theorem limit (u v : T) (n : Nat) :
    cof (node 0 (amount (top u v))) = .omega ∧
    fs (node 0 (amount (top u v))) (natT n) = node 0 (amount (around u v (series u v n))) := by
  have hn : amount (top u v) ≠ z := fun e => (by decide : Inlay.stop ≠ z) (app_eq_z e).1
  have hc := arg_cof u v
  constructor
  · rw [node,cof,if_neg hn,if_neg (by rw [not_succ_of_cof_big hc];decide),hc];rfl
  rw [node,fs_psi_diag hn hc (by decide),show idx 0 = one from rfl,gamma,arg_fs];rfl

#print axioms stable
#print axioms step
#print axioms limit
end Double
end Pocket
end Ytosk.Inverse.Vault
