import Inverse.VaultSolve

/-! # All normalized finite-index bodies in the 310 position, and their limit 421 -/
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

variable {W : Room}
theorem normalized (g y : T) (lim : y ≤ Inlay.stop) : Across W g y := by
  induction y using WellFounded.induction wf_OT with
  | h y ih =>
    intro d R h c hf P b s hb hs ho
    have hy := Spire.inner_ot c (b:=b) (x:=node 0 y) ho
    have hi : Below W g y := fun {v} hot hl => ih v ⟨isOT_arg hot,isOT_arg hy,hl⟩ (hl.le.trans lim)
    have hp : Prefix d (block 0 d R) (node 0 y) := Vault.pre h
    let D : trio.State := ⟨_,hs⟩
    have hr : Roots D.1 (c.val b (node 0 y)) := (c.data s hp hs ho).2.2
    have hd : D.1 = c.leftM P ++ block 0 d R := Spire.ctx c P _
    have ht : standard (c.leftM P ++ block 0 d R) := hd ▸ D.2
    have he := h.focus (s:=0) (d:=d) ht
    cases he with
    | empty => exact W.single hf s hb hs ho
    | @branch k e A y h hk =>
      obtain rfl : k = 0 := by omega
      exact close hp s hs (branch (D:=D) (W.small lim) hf s hb hr hi h hd)
    | active h => exact close hp s hs (active (D:=D) hf s hb hr hi h hd)
    | changing hc ht' hm hz =>
      exact close hp s hs (moving (D:=D) hf s hb hr hi hc ht' hm hz hd)
    | tip h => exact close hp s hs (tip (D:=D) hf s hb hr hi h hd)
    | repeating h => exact close hp s hs (repeat_seq (D:=D) hf s hb hr hi h hd)

    | wall h => exact close hp s hs (span_solved (D:=D) hf s hb hr hi (wall h) hd)
    | ridgeCase => exact close hp s hs (span_solved (D:=D) hf s hb hr hi (ridge _ _ _) hd)
    | tag hh hn =>
      have hw := band (d:=d) (hh.band hn)
      rw [load_eq] at hw
      exact close hp s hs (span_solved (D:=D) hf s hb hr hi hw hd)
    | @initial F y J Q h ht =>
      have hw : Span d g (F (d+1)) y := by
        refine ⟨h.cof,fun n => ?_⟩
        obtain ⟨hj,_,hm⟩ := h.next n
        exact ⟨J n,_,by omega,ht d n,hm d⟩
      exact close hp s hs (span_solved (D:=D) hf s hb hr hi hw hd)

theorem piece (lim : y ≤ Inlay.stop) (h : Piece g 0 d M y) : ValidAt d M (node 0 y) := by
  obtain ⟨L,x,rfl,hr,_⟩ := h
  exact normalized (W:=entrance) _ _ lim hr.body

theorem promote (h : Normal.Run a d M x b) (ha : ∃ r, a = idx r) : Run g a d M x b := by
  induction h with
  | nil => obtain ⟨_,rfl⟩ := ha;exact .nil
  | @snoc a x b w u v r d L R M hp hr ht ho hf ih ih' =>
    have hh : Ramp.Edge a x b r (app u v) :=
      .inl ⟨fun _ _ => Normal.small_app hr.small (Normal.tree_small ht),.inl hf⟩
    exact (ih ha).snoc (ih' ⟨_,rfl⟩) ht ho hh

theorem of_piece (h : Normal.Piece 0 d M y) : ValidAt d M (node 0 y) := by
  obtain ⟨L,x,rfl,hr,_⟩ := h
  exact normalized (W:=entrance) z _ (hr.small.le.trans (by decide : Lift.W ≤ Inlay.stop)) (promote hr ⟨_,rfl⟩).body

def steps (n i : Nat) := liftBy i (stairs n)
def pair (i : Nat) : Mat := [(i+1,1,0),(i+2,2,1)]

theorem stair (n i : Nat) : ValidAt (i+1) (steps (n+2) i) (Low.part (Om (natT (n+2)))) := by
  have hh := (Normal.stair_piece n).lift i
  rw [Nat.add_comm 1 i] at hh
  exact of_piece hh

theorem expand_pair (P : Mat) (i n : Nat) :
    expand (P ++ pair i) n = P ++ steps n i := by
  have h := Mountain.expand_band P (i+1) 1 0 n
  change expand (P ++ pair i) n = _ at h
  rw [h]
  simp [Mountain.flight,Mountain.band,Mountain.tags,steps,stairs,lift_shift,
    TRIO.shiftr01,Function.comp_def,Nat.add_comm,Nat.add_left_comm]
  generalize List.range n = l
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem read_pair (i : Nat) : Prefix (i+1) (pair i) Crown.peak := by
  refine ⟨?_,?_⟩
  · intro j hj
    change j < 2 at hj
    interval_cases j
    · exact le_rfl
    · exact Nat.le_succ _
  intro M x hm ho
  have hh := Deep.tag_cons (Ramp.bare_fleet (i+3) 0 1) (Mountain.bare_bundle 1).ot
    (March.empty (i+2)) hm (c:=Lift.W) (by decide) (by decide) ho
  rw [Mountain.bare_row] at hh
  exact hh

theorem peak_lim (c : Scope d) (b : T) (n : Nat) :
    cof (c.val b Crown.peak) = .omega ∧
    fs (c.val b Crown.peak) (natT n) = c.val b (Low.part (Om (natT n))) := by
  have h := c.lim b (by decide : Crown.peak ≠ z) (by decide) n
  have he : fs Crown.peak (natT n) = Low.part (fs Lift.W (natT n)) :=
    (omega_psi one (by decide : cof Lift.W = .omega) n).2
  rw [he,Mountain.fs_W] at h
  exact h

theorem limit_good (i : Nat) : ValidAt (i+1) (pair i) Crown.peak := by
  intro c hf P b s hb hs ho
  let D : trio.State := ⟨_,hs⟩
  have hr : Roots D.1 (c.val b Crown.peak) := (c.data s (read_pair i) hs ho).2.2
  have hc := (peak_lim c b 0).1
  apply close (read_pair i) s hs
  refine Scheme.solved_seq (D:=D) (by simp [D,Scope.part,pair]) hr hc ?_ known_ind
  intro n
  obtain ⟨hot,hlt⟩ := omega_ot hr.ot hc (n+2)
  refine ⟨_,?_,hot,(Nested.increasing hc (by omega : n < n+2)).le,hlt⟩
  have he : D.1 = c.leftM P ++ pair i := Spire.ctx _ _ _
  rw [(peak_lim c b _).2] at hot ⊢
  rw [he,expand_pair]
  have hl := (omega_ot (by decide : isOT Crown.peak = true) (by decide) (n+2)).2
  rw [show fs Crown.peak (natT (n+2)) = Low.part (fs Lift.W (natT (n+2))) from
    (omega_psi one (by decide : cof Lift.W = .omega) _).2,Mountain.fs_W] at hl
  exact (stair n i).known (hf.lower hl.le) s hb hot

theorem add_pair (g : Entry U v) (hv : v < Lift.W) :
    Entry (join U pair) (app v Crown.peak) :=
  create read_pair (by intro i;simp [pair,lift_shift,TRIO.shiftr01]) limit_good g hv

#print axioms normalized
#print axioms add_pair
end Pocket
end Ytosk.Inverse.Vault

