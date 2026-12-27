import Inverse.MountainRoot
/-! # A marked staircase of arbitrary length -/
namespace Ytosk.Inverse.Mountain
open T Levels Forest
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
variable {a x y v b w u t p q μ η : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}
variable {g : T}
open Badge (Layout Reading Floor Located marked)
open Scheme (Induct Solved solved_seq moving_solved cap_tree cap_solved)
open BMRank (rank)
open Relation Graft
variable {D E : trio.State}

open Witness (highM)
def level (n : Nat) := app Lift.W (node n Lift.W)
def steps (r n : Nat) : Mat := (List.range n).flatMap (fun i => marked (r+i) (r+i+1) [])

theorem steps_next (r n : Nat) : steps r (n+1) = marked r (r+1) (steps (r+1) n) := by
  simp [steps,marked,List.range_succ_eq_map,List.flatMap_map,Nat.add_assoc,
    Nat.add_left_comm,Nat.add_comm]

theorem level_ot (ha : isOT a = true) (n : Nat) : isOT (psi a (level n) z) = true :=
  ledge_ot (k := 1) ha le_rfl n

theorem steps_flight (r n : Nat) : steps r n = flight (r+1) (r+1) 1 n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => rw [steps_next,flight_next,ih];rfl

theorem stair_rep (n : Nat) : Rep highM.1 Lift.W (highM.1 ++ steps 0 (n+1)) (psi z (level n) z) := by
  obtain ⟨_,hr⟩ := trail_run Lift.W z rfl (r := 0) (d := 1) (k := 1) (by decide) (.root (by decide)) le_rfl n
  simp only [List.nil_append,Nat.zero_add] at hr
  rw [steps_flight,flight_end]
  exact ⟨_,_,hr.body,rfl,rfl⟩

def summit : trio.State := ⟨highM.1 ++ [(1,1,1)],Ridge.high.ext⟩
def ceiling := psi z (app Lift.W Lift.W) z

theorem expand_summit (n : Nat) :
    expand summit.1 (n+1) = highM.1 ++ steps 0 n := by
  have he := expand_band [] 0 0 1 (n+1)
  rw [flight_next] at he
  rw [steps_flight]
  exact he

theorem stair_tree (n : Nat) : Tree (highM.1 ++ steps 0 (n+1)) (psi z (level n) z) := by
  have hs : standard (highM.1 ++ steps 0 (n+1)) := by
    rw [← expand_summit]
    exact (trio.step summit _).2
  exact (resolve (D := ⟨_,hs⟩) ⟨Ridge.high.base.seed,rfl⟩ (stair_rep n) (level_ot rfl n)).1

theorem roots : Roots summit.1 ceiling := by
  have ha : Atomic summit.1 := by
    refine ⟨by decide,?_⟩
    intro i hi hl
    change i < 3 at hl
    interval_cases i <;> decide
  have hv : (valuation summit.1).o 0 = ceiling := by decide
  rw [← hv]
  exact Forest.atom (consistent summit.2.1 summit.2.2) ha summit.2.1 summit.2.2 (by rw [hv];decide)

theorem fs_ceiling (n : Nat) : fs ceiling (natT n) = wrap Lift.W (Om (natT n)) := by
  rw [ceiling,(omega_psi _ (by rfl) _).2,fs_app _ (by decide),fs_W];rfl

theorem solved : Solved highM.1 (Rep highM.1 Lift.W) summit ceiling := by
  apply solved_seq (by decide) roots rfl
  · intro n
    rw [expand_summit,fs_ceiling]
    refine ⟨_,stair_rep n,level_ot rfl n,?_,?_⟩
    · exact (wrap_lt _ (psi_lt_psi_z_iff.mpr (.inl (Strip.mono (by omega : n < n+1))))).le
    exact wrap_lt _ (Normal.small_node n _)
  intro E _ _ he ho
  exact (resolve ⟨Ridge.high.base.seed,rfl⟩ he ho).1

theorem summit_tree : Tree summit.1 ceiling := solved.1

theorem full_range : Low.Range highM.1 summit.1 := by
  intro E hc hp he
  rcases (Criterion.lex_le (A := E) (B := summit) he).eq_or_lt with hh|hh
  · rw [Common.injective hh]
    exact ⟨by unfold Certified;rw [summit_tree.eval];exact summit_tree,by decide⟩
  obtain ⟨B,hb,_,v,hv,ho⟩ := solved.2 E hc.1 hp hh
  exact range (D := B) ⟨Ridge.high.base.seed,rfl⟩ hv ho E hc hp (Criterion.not_lex hb)

#print axioms stair_rep
#print axioms summit_tree
#print axioms full_range
end Ytosk.Inverse.Mountain
