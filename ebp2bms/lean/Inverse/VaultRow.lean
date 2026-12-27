import Inverse.VaultStage

/-! # Shifted copies with an arbitrary large prefix inside the first node -/
namespace Ytosk.Inverse.Vault
open T Forest Graft Levels Arbor
open Normal (block feed omega_ot omega_psi many)
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (Front initial)
open Inlay.Sub.Front (Supports Covered)
open Spire (Prefix)
variable {d r e k n : Nat} {a x y v b w u t g : T} {A B C L R M N P Q : Mat} {D : trio.State}
open Crown (Known known_ind)
open Spire (Scope)
variable {c : Scope d} {a' : Tier d}

open Groups (lift_shift)

def panel (d : Nat) (M : Mat) := fixed d ++ M
def amount (u : T) := app Inlay.stop u

structure Row (S : Nat → Mat) (u : T) : Prop where
  pre : ∀ d, Prefix (d+1) (S d) u
  shift : ∀ d, liftBy 1 (S d) = S (d+1)
  high : High (amount u)
  base : ∀ {d} (a' : Tier d), amount u ≤ a'.bound →
    Good a' (panel d (S d)) (node 0 (amount u))
  outer : Supports (panel 1 (S 1)) (amount u)

variable {S : Nat → Mat}

theorem zero : Row (fun _ => []) z := by
  refine ⟨fun _ => Prefix.empty _,fun _ => lift_nil _,?_,?_,?_⟩
  · rw [amount,app_z_right]
    intro q hq
    rw [List.mem_singleton.mp hq];decide
  · intro d a' _
    rw [amount,app_z_right,panel,List.append_nil]
    exact fixed_good
  · rw [amount,app_z_right,panel,List.append_nil]
    exact fun {_ _} s hb hs ho => initial.base s hb hs ho

namespace Row
variable (h : Row S u)

def blockM (S : Nat → Mat) (d n : Nat) := copies (panel d (S d)) 1 n
def iter (u : T) (n : Nat) := (fun x => node 0 (app (amount u) x))^[n] z

include h in
theorem shift_panel (d : Nat) : liftBy 1 (panel d (S d)) = panel (d+1) (S (d+1)) := by
  rw [panel,panel,← h.shift d]
  simp [fixed,shell,block,Canopy.piece,Canopy.inside,lift_shift,TRIO.shiftr01,
    List.map_map,Function.comp_def,Nat.add_comm,Nat.add_left_comm]

include h in
theorem expand_panel (P : Mat) (d n : Nat) :
    expand (P ++ panel d (S d) ++ [(d+1,2,0)]) n = P ++ blockM S d n := by
  let L := Canopy.piece (d+1) 1 Canopy.roof.1 ++ S d
  have hw : Badge.Floor (d+1) L := fun hi =>
    Canopy.floor_app (Canopy.piece_floor _ _ Canopy.roof_tree) (h.pre d).floor hi
  let R := P ++ (d,1,0)::L
  let N := R ++ [(d+1,2,0)]
  have hc : col N R.length = (d+1,2,0) := Blocks.col_right _ [(d+1,2,0)] 0
  have hl : P.length < R.length := by simp [R]
  have hv : col N P.length = (d,1,0) := by
    rw [← col_take _ hl,show N.take R.length = R from List.take_left]
    exact Blocks.col_right _ ((d,1,0)::L) 0
  have hp : par N 0 R.length = some P.length := by
    rw [par0_spec,e0_of_col hc,e0_of_col hv]
    refine ⟨hl,Nat.lt_succ_self _,?_⟩
    intro i hi hi'
    rw [← entry_take _ _ hi',show N.take R.length = R from List.take_left]
    have he : R = (P ++ [(d,1,0)]) ++ L := by simp [R]
    rw [he] at hi' ⊢
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show (P ++ [(d,1,0)]).length ≤ i by simp;omega)
    simp only [List.length_append] at hi'
    rw [← show ix (P++[(d,1,0)]) k = ((P++[(d,1,0)]) : Mat).length+k from rfl,ex0 (by omega : k < L.length)]
    exact hw (by omega)
  have hp' : par N 1 R.length = some P.length := by
    rw [par,hp,climb,if_pos (by rw [e1_of_col hc,e1_of_col hv];decide)]
  have hh := Badge.expand_copy (k:=d) (r:=0) (d:=d+1) (C:=(d,1,0)::L) ⟨by simp,rfl⟩ P hp' n
  rw [show d+1-d = 1 by omega] at hh
  exact hh

include h in
theorem block_succ (d n : Nat) :
    blockM S d (n+1) = panel d (S d) ++ blockM S (d+1) n := by
  rw [blockM,Normal.next_copy,blockM,← h.shift_panel]
  congr 1
  simp [copies,lift_shift,TRIO.shiftr01,List.map_flatMap,Function.comp_def,Nat.add_assoc,Nat.add_comm]

def stem (a' : Tier d) (hl : amount u ≤ a'.bound) (h : Row S u) : Stem a' u :=
  ⟨S d,u,h.pre d,⟨z,(app_z_right _).symm,.inl rfl⟩,h.base a' hl⟩

include h in
theorem run (a' : Tier d) (hl : amount u ≤ a'.bound) (n : Nat) :
    Good a' (blockM S d n) (iter u n) := by
  induction n generalizing d with
  | zero =>
    intro c hc
    have he : c.win (liftBy d []) z := a'.fill hc Normal.empty_tree
    rw [lift_nil] at he
    exact fun {_ _} s hb hs ho => he s hb hs ho
  | succ n ih =>
    rw [h.block_succ,iter,Function.iterate_succ_apply']
    intro c hc
    have hh : ((h.stem a' hl).scope c).win (blockM S (d+1) n) (iter u n) :=
      ih (nextTier a' u hl h.high) le_rfl _ ⟨c,h.stem a' hl,hc,rfl⟩
    simp only [Scope.win,Scope.part,Stem.scope,Stem.item,stem,List.append_assoc] at hh
    rw [panel,List.append_assoc]
    exact fun {_ _} s hb hs ho => hh s hb hs ho

#print axioms expand_panel
#print axioms run
end Row
end Ytosk.Inverse.Vault
