import Inverse.CanopyValue

/-! # Finite lists of upgraded pairs with nonempty payloads -/
namespace Ytosk.Inverse.Canopy
open T Levels Forest Graft
open Groups (liftBy lift_shift lift_length Sound)
open Stack (Tree Roots)
open Badge (Layout Floor)
open Woods (list mem sorted Ground)
open Deep (Place Slice Values Reading Outside floor Open)
open Mountain (box upper row weight Cargo no_bumps child_list Clear Between)
open Weak.Upper (threshold)
open March (Front chain)
open Port (core)
open Ramp (ridge)
variable {P A N M Q R L : Mat} {d r i j p n s k q : Nat} {x y a b c g : T} {ρ : Valn}
variable {D : Set Nat}
variable {S U : Cargo}
open Ramp (prior)
open Normal (many)

open Mountain (repeated Copies Above above_append)
open Deep (shift)
def raised (S : Cargo) : Cargo := S.map fun u => (u.1,app Lift.W u.2)
def total (S : Cargo) := weight (raised S)
def entries (d r : Nat) (S : Cargo) := S.flatMap fun u => piece d r u.1

def Positive (S : Cargo) := ∀ u ∈ S, Tree u.1 u.2 ∧ u.1 ≠ []

structure Good (S : Cargo) : Prop where
  pos : Positive S
  root : isOT (psi z (total S) z) = true

abbrev Series := {S : Cargo // Good S}
variable {H : Series}
def empty : Series := ⟨[],by exact ⟨by simp [Positive],rfl⟩⟩

theorem entries_cons (d r : Nat) (M : Mat) (x : T) (S : Cargo) :
    entries d r ((M,x)::S) = piece d r M ++ entries d r S := rfl

theorem total_cons (M : Mat) (x : T) (S : Cargo) :
    total ((M,x)::S) = app (fruit x) (total S) := rfl

theorem entries_app (d r : Nat) (S U : Cargo) :
    entries d r (S++U) = entries d r S ++ entries d r U := by simp [entries]

theorem total_app (S U : Cargo) : total (S++U) = app (total S) (total U) := by
  simp [total,raised,Mountain.weight_app]

theorem snoc (d r : Nat) (S : Cargo) (M : Mat) (x : T) :
    entries d r (S++[(M,x)]) = entries d r S ++ piece d r M := by simp [entries]

theorem add (S : Cargo) (M : Mat) (x : T) :
    total (S++[(M,x)]) = app (total S) (fruit x) := by
  rw [total_app,total_cons,show total [] = z from rfl,app_z_right]

theorem total_repeat (M : Mat) (x : T) (n : Nat) :
    total (repeated M x n) = mulT (fruit x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeated,List.replicate_succ,total_cons,← repeated,ih];rfl

theorem entries_repeat (d r : Nat) (M : Mat) (x : T) (n : Nat) :
    entries d r (repeated M x n) = many (piece d r M) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeated,List.replicate_succ',snoc,← repeated,ih];simp [many,List.range_succ]

theorem Positive.left (hs : Positive (S++U)) : Positive S := fun _ hx => hs _ (List.mem_append_left _ hx)
theorem Positive.right (hs : Positive (S++U)) : Positive U := fun _ hx => hs _ (List.mem_append_right _ hx)
theorem Positive.join (hs : Positive S) (hu : Positive U) : Positive (S++U) :=
  fun p hp => (List.mem_append.mp hp).elim (hs p) (hu p)

theorem Positive.snoc (hs : Positive S) (ht : Tree M x) (hm : M ≠ []) : Positive (S++[(M,x)]) :=
  hs.join (by intro p hp;rw [List.mem_singleton.mp hp];exact ⟨ht,hm⟩)

theorem Positive.repeat (ht : Tree M x) (hm : M ≠ []) (n : Nat) : Positive (repeated M x n) := by
  intro p hp
  obtain rfl := (List.mem_replicate.mp hp).2
  exact ⟨ht,hm⟩

theorem Good.left (hs : Good (S++[(M,x)])) : Good S := by
  have ho := hs.root;rw [add] at ho
  exact ⟨hs.pos.left,ot_prefix ho⟩

theorem Good.mem (hs : Good S) (ht : x ∈ summands (total S)) : threshold ≤ x := by
  have hh := hs.pos
  clear hs
  induction S with
  | nil => contradiction
  | cons u S ih =>
    obtain ⟨M,y⟩ := u
    obtain ⟨hv,hn⟩ := hh _ List.mem_cons_self
    rw [total_cons,summands_app] at ht
    rcases List.mem_append.mp ht with ht|ht
    · rw [List.mem_singleton.mp ht]
      apply Nested.upper_mono.monotone
      apply app_le_app_left
      have hy := (hv.child hn 0).2
      exact succ_le_of_lt ((z_le _).trans_lt hy)
    exact ih ht (fun _ hl => hh _ (List.mem_cons_of_mem _ hl))

theorem Good.mass (hs : Good S) (hn : S ≠ []) : Mountain.Mass (total S) := by
  refine ⟨isOT_arg hs.root,?_,fun _ ht => (show Lift.W ≤ threshold by decide).trans (hs.mem ht)⟩
  cases S with
  | nil => contradiction
  | cons u S =>
    obtain ⟨M,x⟩ := u
    rw [total_cons]
    exact (Mountain.upper_ge _).trans (le_app_self _ _)

theorem single : Tree [(0,0,0)] one := by
  have ht := Tree.two (.diag 0)
  rw [Interval.diag_val,if_pos rfl] at ht
  exact ht

theorem copies_root (n : Nat) : isOT (psi z (mulT threshold n) z) = true := by
  refine isOT_psi_iff.mpr ⟨rfl,isOT_mulT (by decide) ⟨_,_,rfl⟩ _,rfl,z_le _,?_⟩
  induction n with
  | zero => simp [mulT,comps]
  | succ n ih =>
    intro q hq
    rw [mulT,comps_app] at hq
    rcases List.mem_append.mp hq with hq|hq
    · exact (comps_lt (show isOT (psi z threshold z) = true by decide) _ hq).trans_le (le_app_self _ _)
    apply (ih _ hq).trans_le
    rw [mulT_succ'];exact le_app_self _ _

def ones (h : Nat) : Series :=
  ⟨repeated [(0,0,0)] one h,Positive.repeat single (by decide) _,by rw [total_repeat];exact copies_root _⟩

theorem ones_total (n : Nat) : total (ones n).1 = mulT threshold n := total_repeat _ _ _

theorem ones_entries (d r n : Nat) :
    entries d r (ones n).1 = many (Grove.Peak.top r d) n := by
  rw [ones,Subtype.coe_mk,entries_repeat]
  simp [piece,inside,lift_shift,TRIO.shiftr01,Grove.Peak.top]

#print axioms Good.mem
#print axioms ones_total
end Ytosk.Inverse.Canopy

