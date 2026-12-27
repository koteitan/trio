import Inverse.PortDeck

/-! # The second (210) and the corresponding diagonal sequence -/
namespace Ytosk.Inverse.Port
open T Levels Forest Relation Graft
open Groups (liftBy Sound)
open Stack (Tree Roots)
open Principal (standard)
open Witness (highM)
open Mountain (Cargo box upper weight row shelf fs_W)
open Dock (Result extend_range)
open BMRank (rank)
open Ramp (ridge)
variable {k n : Nat} {D E : trio.State} {L S : Cargo} {P M Q : Mat} {x b y t : T}

def summit : trio.State := ⟨Climb.summit.1 ++ [(2,1,0)],Locate.accepts_iff.mp (by decide)⟩
def argTop := app ridge Pier.endArg
def ceiling := psi z argTop z

theorem summit_roots : Roots summit.1 ceiling := by
  have ha : Atomic summit.1 := by
    refine ⟨by decide,?_⟩
    intro i hi hl
    change i < 5 at hl
    interval_cases i <;> decide
  have hv : (valuation summit.1).o 0 = ceiling := by decide
  rw [← hv]
  exact Forest.atom (consistent summit.2.1 summit.2.2) ha summit.2.1 summit.2.2 (by rw [hv];decide)

theorem seed : SeedOK z argTop z Climb.ceiling := by
  have hs : Ramp.Soft ridge argTop := by
    refine ⟨by decide,?_⟩
    intro u c _ _ g hg
    exact .inl (comps_lt Climb.ot _ (comps_mono (z_le _) hg)).le
  exact hs.seed summit_roots.ot rfl le_rfl Climb.ot (by decide)

def Stage (M : Mat) (t : T) := M = Climb.summit.1 ∧ t = Climb.ceiling ∨ Represents M t

theorem stage (h : Stage D.1 t) (ho : isOT t = true) :
    Tree D.1 t ∧ Low.Range highM.1 D.1 := by
  rcases h with ⟨he,rfl⟩|⟨L,h,he,rfl⟩
  · rw [he];exact ⟨ClimbCut.summit_tree,ClimbCut.full_range⟩
  obtain ⟨hb,hr⟩ := resolve h he ho
  exact ⟨hb.seed.tree,hr⟩

theorem next_stage (j : Nat) (ht : Tree (expand summit.1 (j+1)) (gamS z argTop Climb.ceiling j)) :
    Stage (Climb.summit.1 ++ liftBy 2 (expand summit.1 (j+1))) (gamS z argTop Climb.ceiling (j+1)) := by
  have hn : expand summit.1 (j+1) ≠ [] := by
    intro he
    have hx := ht.eval
    rw [he] at hx
    cases j <;> contradiction
  have ho := isOT_arg (isOT_diag_seed summit_roots.ot (show cof argTop = .big z by rfl) (lt_irrefl' _) seed j)
  have hv := Valid.nil.more ht (.inr hn) ho
  exact .inr ⟨_,⟨hv,by simp⟩,by rw [deck_snoc];rfl,by rw [term,value_more];rfl⟩

theorem solved : Scheme.Solved highM.1 Stage summit ceiling := by
  obtain ⟨ht,hh⟩ := Nested.cap_tree (D := summit) (A := Climb.summit.1) (e := 2)
    (H := Stage) rfl (by decide) rfl summit_roots seed (.inl ⟨rfl,rfl⟩) next_stage
    (fun _ _ _ h ho => (stage h ho).1)
  exact Scheme.cap_solved (by decide) ht hh

theorem summit_tree : Tree summit.1 ceiling := solved.1

theorem full_range : Low.Range highM.1 summit.1 :=
  extend_range solved ⟨by unfold Certified;rw [summit_tree.eval];exact summit_tree,by decide⟩
    (Low.Range.refl _) (fun _ _ _ he ho => (stage he ho).2)

#print axioms summit_tree
#print axioms full_range
end Ytosk.Inverse.Port

