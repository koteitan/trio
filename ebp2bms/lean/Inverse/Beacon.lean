import Inverse.Dock

/-! # The first fixed point of x ↦ psi_0(psi_omega(x)) -/
namespace Ytosk.Inverse.Beacon
open T Levels Forest Mountain Relation Graft
open Groups (liftBy Sound)
open Stack (Tree Roots)
open Principal (standard)
open Witness (highM)
open Scheme (Solved solved_seq Induct)
open Normal (omega_psi omega_ot)
open BMRank (rank)
variable {k n : Nat} {D E : trio.State} {L S : Cargo} {P M Q : Mat} {x b y t : T}

def summit : trio.State := trio.step (trio.step (trio.step (Snoc.first 1) 1) 2) 1
def ceiling := psi z (upper (Om one)) z
def tower : Nat → T
  | 0 => z
  | n+1 => psi z (upper (tower n)) z

theorem summit_eq : summit.1 = [(0,0,0),(1,1,1),(2,1,0)] := by decide

theorem expand_summit (n : Nat) :
    expand summit.1 n = (List.range n).flatMap (fun k =>
      highM.1.map (fun c => (c.1+k*2,c.2))) := by
  have hp : par summit.1 (TRIO.srow summit.1 (summit.1.length-1)) (summit.1.length-1) = some 0 := by decide
  rw [expand_eq_gexp _ _ (by decide) (by decide) hp]
  change TRIO.gexp summit.1 0 2 2 0 n = _
  have hg (j : Nat) : TRIO.gcopy summit.1 0 2 2 0 j = highM.1.map (fun c => (c.1+j*2,c.2)) := by
    simp [TRIO.gcopy,List.range'_succ];rfl
  simp [TRIO.gexp,TRIO.gcopies,hg]

theorem step (n : Nat) : expand summit.1 (n+1) = highM.1 ++ liftBy 2 (expand summit.1 n) := by
  rw [expand_summit,expand_summit,Nat.add_comm n 1,List.range_add,
    List.flatMap_append,List.flatMap_map,Groups.lift_shift,TRIO.shiftr01,List.map_flatMap]
  simp [Function.comp_def,Nat.add_mul,Nat.add_comm,Nat.add_left_comm]

theorem fs_ceiling (n : Nat) : fs ceiling (natT n) = tower (n+1) := by
  have hh (x : T) : fs (upper (Om one)) x = upper x := rfl
  have hg : gam z (upper (Om one)) n = tower n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [gam,hh,ih];rfl
  rw [ceiling,fs_psi_diag (by decide) (by rfl : cof (upper (Om one)) = .big z) (by decide),hg,hh]
  rfl

theorem roots : Roots summit.1 ceiling := by
  have ha : Atomic summit.1 := by
    rw [summit_eq]
    refine ⟨by decide,?_⟩
    intro i hi hl
    change i < 3 at hl
    interval_cases i <;> decide
  have hv : (valuation summit.1).o 0 = ceiling := by decide
  rw [← hv]
  exact Forest.atom (consistent summit.2.1 summit.2.2) ha summit.2.1 summit.2.2 (by rw [hv];decide)

theorem expanded (n : Nat) :
    Dock.Result (expand summit.1 (n+1)) (upper (tower n)) := by
  induction n with
  | zero =>
    rw [step,expand_summit]
    change Dock.Result (highM.1 ++ liftBy 2 []) Lift.W
    rw [lift_nil,List.append_nil]
    exact ⟨⟨Ridge.high.base.seed,rfl⟩,fun _ _ hl hh => (hh hl).elim⟩
  | succ n ih =>
    let L : Cargo := [(expand summit.1 (n+1),tower (n+1))]
    have ht : Tree (expand summit.1 (n+1)) (tower (n+1)) := ih.1.seed.tree
    have hb : Bundle L := Bundle.nil.more ht (upper_ot ht)
    have he : (trio.step summit (n+2)).1 = Dock.deck L := by
      change expand summit.1 (n+2) = _
      rw [step]
      simp [L,Dock.deck,unitRow,row,box,show highM.1 = [(0,0,0),(1,1,1)] from rfl]
    have ho := (omega_ot roots.ot rfl (n+1)).1
    rw [fs_ceiling] at ho
    have hx : weight L = upper (tower (n+1)) := by simp [L,weight]
    have hv := Dock.resolve hb he (by rw [Dock.term,hx];exact ho)
    rw [hx] at hv
    exact hv

theorem child (n : Nat) : Tree (expand summit.1 n) (tower n) := by
  cases n with
  | zero => rw [expand_summit];exact Normal.empty_tree
  | succ n => exact (expanded n).1.seed.tree

theorem summit_tree : Tree summit.1 ceiling := by
  refine .node tower summit.2.1 summit.2.2 roots (fun n _ => child n) ?_ ?_
  · intro n _
    cases n with
    | zero => exact z_lt_psi _ _ _
    | succ n => rw [← fs_ceiling];exact (omega_ot roots.ot rfl _).2
  intro y hy hl
  obtain ⟨n,he⟩ := fs_cof_omega _ roots.ot rfl _ hy hl
  rw [fs_ceiling] at he
  exact ⟨n+1,he.le⟩

theorem full_range : Low.Range highM.1 summit.1 := by
  intro E hc hp he
  rcases (Criterion.lex_le (A := E) (B := summit) he).eq_or_lt with hh|hh
  · rw [Common.injective hh]
    exact ⟨by unfold Certified;rw [summit_tree.eval];exact summit_tree,by decide⟩
  rw [BMRank.eqn summit (by decide),Ordinal.lt_iSup_iff] at hh
  obtain ⟨n,hg⟩ := hh
  exact (expanded n).2 E hc hp (Criterion.not_lex ((Order.lt_succ_iff.mp hg).trans
    (BMRank.le (expansion_reach summit (Nat.le_succ n)))))

#print axioms fs_ceiling
#print axioms summit_tree
#print axioms full_range
end Ytosk.Inverse.Beacon
