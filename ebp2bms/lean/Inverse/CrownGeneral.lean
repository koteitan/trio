import Inverse.CrownBranch

/-! # Every normalized positive forest under the last 210, and all staircase heights -/
namespace Ytosk.Inverse.Crown
open T Forest Graft Levels Normal
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (Front initial)
open Inlay.Sub.Front (Supports Covered)
open Spire (Prefix)
variable {d r e k n : Nat} {a x y v b w u t : T} {A B C L R M N P Q : Mat} {D : trio.State}

theorem normalized (h : Body (idx 0) 3 R y) : Good (block 0 2 R) (node 0 y) := by
  induction y using WellFounded.induction wf_OT generalizing R with
  | h y ih =>
    intro f hf P b s hb hs ho
    have hy : isOT (node 0 y) = true :=
      isOT_app_right (isOT_arg (isOT_app_right (isOT_arg ho)))
    have hi : Below y := fun {_ v} hv hot hl => ih v ⟨isOT_arg hot,isOT_arg hy,hl⟩ hv
    have hp : Prefix 2 (block 0 2 R) (node 0 y) := pre h
    let D : trio.State := ⟨_,hs⟩
    have hr : Roots D.1 (f.val b (node 0 y)) := ((Spire.Scope.root f).data s hp hs ho).2.2
    have hd : D.1 = P ++ f.fixed ++ block 0 2 R := (List.append_assoc _ _ _).symm
    have ht : standard (P ++ f.fixed ++ block 0 2 R) := hd ▸ D.2
    have he := h.focus (s:=0) (d:=2) ht
    cases he with
    | empty => exact Spire.first.single (c:=Spire.Scope.root f) ⟨f,rfl⟩ s hb hs ho
    | @branch k e A y h hk =>
      obtain rfl : k = 0 := by omega
      exact close hp s hs (branch (D:=D) hf s hb hr hi h hd)
    | active h => exact close hp s hs (active (D:=D) hf s hb hr hi h hd)
    | changing hc ht' hm hz =>
      exact close hp s hs (moving (D:=D) hf s hb hr hi hc ht' hm hz hd)
    | tip h => exact close hp s hs (tip (D:=D) hf s hb hr hi h hd)
    | repeating h => exact close hp s hs (repeat_seq (D:=D) hf s hb hr hi h hd)

theorem piece (h : Piece 0 2 M y) : Good M (node 0 y) := by
  obtain ⟨L,x,rfl,hr,_⟩ := h
  exact normalized hr.body

def steps (n : Nat) := liftBy 1 (stairs n)

theorem stair (n : Nat) : Good (steps (n+2)) (Low.part (Om (natT (n+2)))) :=
  piece ((stair_piece n).lift 1)

def limitM : Mat := [(2,1,0),(3,2,1)]
def peak := Low.part Lift.W

theorem expand_limit (P : Mat) (n : Nat) :
    expand (P ++ limitM) n = P ++ steps n := by
  have h := Mountain.expand_band P 2 1 0 n
  change expand (P ++ limitM) n = _ at h
  rw [h]
  simp [Mountain.flight,Mountain.band,Mountain.tags,steps,stairs,Groups.lift_shift,
    TRIO.shiftr01,Function.comp_def,Nat.add_comm,Nat.add_left_comm]
  generalize List.range n = l
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem peak_read : Prefix 2 limitM peak := by
  refine ⟨?_,?_⟩
  · intro i hi
    change i < 2 at hi
    interval_cases i <;> decide
  intro M x hm ho
  exact Deep.tag_cons (Ramp.bare_fleet 4 0 1) (Mountain.bare_bundle 1).ot
    (March.empty 3) hm (c:=Lift.W) (by decide) (by decide) ho

#print axioms normalized
#print axioms stair
#print axioms expand_limit
#print axioms peak_read
end Ytosk.Inverse.Crown

