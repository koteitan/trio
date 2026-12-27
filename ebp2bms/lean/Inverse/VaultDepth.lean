import Inverse.VaultOver

/-! # The same placement condition below any number of paired nodes -/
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


def allDepths : Room where
  mem := Over
  allows _ := True
  small _ := trivial
  lower := Over.lower
  fill := Over.fill
  copies := fun {_ _} hp hs hx n {_} _ hc => Over.copies hp hs hx n _ hc
  diagonal := by
    intro d c x a y t h hd b w
    cases h with
    | outer h => exact h.diagonal hd b w
    | @inner S U u v _ i c h g hv W ha hc =>
      have hh := hd.append v hd.ne_z
      have hx : DiagAt a y t (node 1 (app v x)) := .arg hh.ne_z hh.not_succ hh
      have hf := hx.append (amount u) hx.ne_z
      have hz : DiagAt a y t (node 0 (app (amount u) (node 1 (app v x)))) := .arg hf.ne_z hf.not_succ hf
      rw [amount,around,← app_assoc] at hc
      change W.mem c (node 0 (app (amount u) (node 1 (app v x)))) at hc
      have he := W.diagonal hc hz b w
      rw [node,fsD_psi hf.ne_z hf.not_succ,fsD_app _ hx.ne_z,node,
        fsD_psi hh.ne_z hh.not_succ,fsD_app _ hd.ne_z] at he
      exact he
  seed := by
    intro d c y b w h _ hb hd ho
    cases h with
    | outer h => exact h.seed hb hd ho
    | @inner S U u v _ i c h g hv W ha hc =>
      have he (x : T) : (sub h g c).val b (node 0 x) = c.val b (node 0 (second u v x)) := by
        rw [second_eq];rfl
      have hf : (sub h g c).arg b (node 0 y) = c.arg b (node 0 (second u v y)) := by
        rw [second_eq];rfl
      rw [he] at ho
      rw [he,hf]
      have ht := hd.twice hv (Spire.inner_ot c (b:=b) (x:=node 0 (second u v y)) ho)
      exact W.seed hc (ha (.inl le_rfl)) hb ht ho

theorem solid_panel (h : Stable S u) (g : Solid U v) (hv : v < Lift.W) :
    Solid (join U (fun i => panel (i+1) (S (i+1)))) (app v (node 0 (amount u))) :=
  assemble (fun i => panel_pre (h.row.pre (i+1))) (fun i => h.row.shift_panel (i+1))
    (fun i => (h allDepths (fun _ => trivial)).holds (i+1)) g hv

#print axioms allDepths
#print axioms solid_panel
end Pocket
end Ytosk.Inverse.Vault
