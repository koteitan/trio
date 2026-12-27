import Inverse.GroveTop

/-! # Iteration of the same argument at each successive depth -/
namespace Ytosk.Inverse.Grove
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
namespace Peak

open Normal (feed)
open Principal (standard)
open Low (part)

def tail : Nat → T
  | 0 => z
  | n+1 => part (app threshold (tail n))

def term (n : Nat) := psi z (app threshold (tail n)) z
def ceiling := psi z (app threshold (Om two)) z

theorem cofinality : cof ceiling = .omega := by decide

theorem fs_eq (n : Nat) : fs ceiling (natT n) = term n := by
  have hn : app threshold (Om two) ≠ z := by decide
  have hh : cof (app threshold (Om two)) = .big one := by decide
  have he (x : T) : fs (app threshold (Om two)) x = app threshold x := by
    rw [fs_app _ (by decide : Om two ≠ z)];rfl
  have hg : gam one (app threshold (Om two)) n = tail n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [gam,he,ih];rfl
  rw [ceiling,fs_psi_diag hn hh (by decide),hg,he];rfl

theorem term_ot (n : Nat) : isOT (term n) = true := by
  rw [← fs_eq];exact (Normal.omega_ot (by decide) cofinality _).1

theorem arg_ot (n : Nat) : isOT (app threshold (tail n)) = true := isOT_arg (term_ot n)
theorem tail_ot (n : Nat) : isOT (tail n) = true := isOT_app_right (arg_ot n)

theorem parts (n : Nat) (h : threshold < app threshold (tail n)) :
    hiP one (app threshold (tail n)) = threshold ∧ loP one (app threshold (tail n)) ≠ z := by
  cases n with
  | zero => rw [tail,app_z_right] at h;exact (lt_irrefl _ h).elim
  | succ n =>
    rw [tail]
    exact ⟨rfl,by change part _ ≠ z;simp [part]⟩

theorem feed_eq (a : T) (n : Nat) : feed a threshold 0 (app threshold (tail n)) =
    app threshold (tail (n+1)) :=
  step_append (tail_ot (n+1)) (arg_ot (n+1)) (fun h _ => parts n h)

theorem edge (n : Nat) (ha : isOT (psi a (app threshold (tail (n+1))) z) = true) :
    Ramp.Edge a threshold threshold 0 (app threshold (tail n)) := by
  exact .inl ⟨fun h => (show threshold ≠ z by decide) h |>.elim,
    .inl ⟨tail_ot (n+1),by rw [feed_eq];exact ha,arg_ot (n+1),arg_ot (n+1),
      fun _ h _ => parts _ h,fun he => (show threshold ≠ z by decide) he |>.elim⟩⟩

def rowAt (d : Nat) := (d,1,0)::top 1 (d+1)
def blocks (d n : Nat) := (List.range n).flatMap fun k => rowAt (d+k)

theorem blocks_next (d n : Nat) : blocks d (n+1) = rowAt d ++ blocks (d+1) n := by
  rw [blocks,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,blocks]
  simp [Nat.add_right_comm];rfl

theorem inner (g : T) (d n : Nat) :
    Run g (idx 0) (d+1) (top 1 (d+1) ++ blocks (d+1) n)
      (app threshold (tail n)) (app threshold (tail n)) := by
  induction n generalizing d with
  | zero => rw [tail,app_z_right,show blocks (d+1) 0 = [] by rfl,List.append_nil];exact run g 0 _
  | succ n ih =>
    have ht := (run g 0 (d+1)).attach (ih (d+1)) (edge n (tail_ot (n+2)))
    rw [feed_eq] at ht
    rw [blocks_next,rowAt,List.cons_append];exact ht

theorem rep (P : Mat) (n : Nat) : Rep P threshold (P ++ blocks 1 n) (term n) := by
  have hr : Run threshold z 1 [] threshold threshold := .root (by decide)
  cases n with
  | zero => exact ⟨_,_,hr.body,rfl,rfl⟩
  | succ n =>
    have ht := hr.attach (inner threshold 1 n) (edge n (term_ot (n+1)))
    rw [feed_eq] at ht
    exact ⟨_,_,ht.body,by rw [blocks_next,rowAt,List.cons_append];rfl,rfl⟩

theorem base : After.Base Fan.summit.1 threshold :=
  ⟨⟨Weak.fan_base.atomic,Weak.fan_base.tree,by decide,Weak.fan_base.high⟩,by decide⟩

theorem build (n : Nat) (hs : standard (Fan.summit.1 ++ blocks 1 n)) :
    Tree (Fan.summit.1 ++ blocks 1 n) (term n) :=
  (resolve (D:=⟨_,hs⟩) base (rep _ _) (term_ot n)).1


set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def roof : trio.State :=
  ⟨Weak.Quad.limit Fan.summit.1 ++ [(2,2,0)],Weak.Stairs.fan_higher⟩

theorem expansion (n : Nat) : expand roof.1 n = Fan.summit.1 ++ blocks 1 n := by
  have hp : par roof.1 (TRIO.srow roof.1 (roof.1.length-1)) (roof.1.length-1) = some 4 := by decide
  rw [expand_eq_gexp _ _ (by decide) (by decide) hp]
  change TRIO.gexp roof.1 4 4 1 0 n = _
  have hh (j : Nat) : TRIO.gcopy roof.1 4 4 1 0 j = rowAt (1+j) := by
    simp [TRIO.gcopy,List.range'_succ,rowAt,top,Nat.add_comm,Nat.add_left_comm]
    decide
  simp only [TRIO.gexp,TRIO.gcopies,hh,blocks]
  rfl

theorem line_tree (n : Nat) : Tree (trio.step roof n).1 (term n) := by
  have hs : standard (expand roof.1 n) := (trio.step roof n).2
  change Tree (expand roof.1 n) _
  rw [expansion] at hs ⊢; exact build n hs

theorem roof_tree : Tree roof.1 ceiling := by
  have he : evaluate roof.1 = ceiling := by decide
  have ha : Atomic roof.1 := by
    change Atomic (Fan.summit.1 ++ Weak.Quad.block ++ [(2,2,0)])
    rw [List.append_assoc];exact (Weak.Blocks.large Weak.fan_regular.toLarge
      (Weak.Blocks.more Weak.Quad.block_ok 2)).atomic
  have hr : Roots roof.1 ceiling := by
    rw [← he,Weak.atomic_root ha roof.2.1 roof.2.2]
    exact Forest.atom (consistent roof.2.1 roof.2.2) ha roof.2.1 roof.2.2
      (by rw [← Weak.atomic_root ha roof.2.1 roof.2.2,he];decide)
  refine .node term roof.2.1 roof.2.2 hr (fun n _ => line_tree n) ?_ ?_
  · intro n _
    rw [← fs_eq];exact (Normal.omega_ot hr.ot cofinality n).2
  intro y hy hu
  obtain ⟨n,he⟩ := fs_cof_omega _ hr.ot cofinality _ hy hu
  rw [fs_eq] at he
  exact ⟨n,he.le⟩

#print axioms rep
#print axioms expansion
#print axioms line_tree
#print axioms roof_tree
end Peak
end Ytosk.Inverse.Grove

