import Inverse.VaultNormalize

/-! # The same marked prefix can occur again below 220 -/
namespace Ytosk.Inverse.Vault
open T Forest Graft Levels
open Arbor
open Normal (block many omega_ot omega_psi small_app small_node)
variable {g : T}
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

variable {S : Nat → Mat}
variable {U : Nat → Mat}

open Groups (lift_shift)

set_option maxHeartbeats 3500000
namespace Pocket
open Entry (under around join)
variable {V : Nat → Mat}

theorem fixed_good {W : Room} : Holds W d (fixed d) Inlay.slot := by
  intro c hf P b s hb hs ho
  have hp := shell_pre d Canopy.roof_tree (by decide)
  let D : trio.State := ⟨_,hs⟩
  have hr : Roots D.1 (c.val b Inlay.slot) := (c.data s hp hs ho).2.2
  have hd : D.1 = c.leftM P ++ shell d Canopy.roof.1 := Spire.ctx c P _
  have hc := c.lim b Inlay.slot_ne (by decide)
  change Prefix d (fixed d) Inlay.slot at hp
  apply close hp s hs
  refine Scheme.moving_solved (D:=D) ⟨by omega,(hc 0).1,?_⟩ Canopy.roof_tree
    (by decide) (by decide) (hd.trans (shell_form _ _ _)) hr known_ind
  intro n N ht
  have hco : cof Canopy.ceiling = .omega := by decide
  have hn : N ≠ [] := by
    rintro rfl
    exact Normal.omega_pos hco n ht.eval.symm
  have hl := (omega_ot Canopy.ceiling_ot hco (n+1)).2
  have hot := (omega_ot hr.ot (hc 0).1 (n+1)).1
  rw [(hc _).2,slot_fs] at hot ⊢
  rw [← shell_form]
  have hlt : shellTerm (fs Canopy.ceiling (natT (n+1))) < Inlay.slot :=
    psi_lt_psi_z_iff.mpr (.inr ⟨rfl,Canopy.fruit_mono hl⟩)
  exact (normalized (W:=W) z _ (Canopy.fruit_mono hl).le (shell_body d ht hn hl)).known (W.lower hf hlt.le) s hb hot


def again (i : Nat) := fixed (i+1)
theorem add_fixed (g : Entry U v) (hv : v < Lift.W) :
    Entry (join U again) (app v Inlay.slot) := by
  refine create (fun _ => shell_pre _ Canopy.roof_tree (by decide)) ?_ (fun _ => fixed_good (W:=entrance)) g hv
  intro i
  simpa [panel,again] using zero.shift_panel (i+1)

theorem repeat_fixed (n : Nat) : Entry (fun i => many (again i) n) (mulT Inlay.slot n) := by
  induction n with
  | zero => exact Entry.empty
  | succ n ih =>
    have ht (j : Nat) : mulT Inlay.slot j < Lift.W := by
      induction j with
      | zero => exact z_lt_psi _ _ _
      | succ j hj => exact small_app (small_node _ _) hj
    have he (j : Nat) : mulT Inlay.slot (j+1) = app (mulT Inlay.slot j) Inlay.slot := by
      induction j with
      | zero => exact mulT_one _ ⟨_,_,rfl⟩
      | succ j hj =>
        change app Inlay.slot (mulT Inlay.slot (j+1)) = app (app Inlay.slot (mulT Inlay.slot j)) Inlay.slot
        rw [hj,app_assoc]
    have hm : (fun i => many (again i) (n+1)) = join (fun i => many (again i) n) again := by
      funext i; simp [many,List.range_succ,join]
    rw [he,hm]
    exact add_fixed ih (ht _)

#print axioms add_fixed
#print axioms repeat_fixed
end Pocket
end Ytosk.Inverse.Vault

