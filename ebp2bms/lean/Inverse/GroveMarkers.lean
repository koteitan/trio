import Inverse.GroveCopies

/-! # Any finite number of empty markers after the peak -/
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
namespace AfterPeak
open Peak (top pair)
open Mountain (bare bare_row bare_weight bare_bundle)
variable {S : Cargo}

open Normal (omega_psi omega_ot)
open Mountain (tags)
open March (Read)
open Principal (standard)
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def roof : trio.State := ⟨[(0,0,0),(1,1,1),(2,1,0),(2,0,0),(1,1,1),(2,0,0)],
  Locate.accepts_iff.mp (by decide)⟩

def ceiling := psi z (app threshold (upper one)) z
def points (n : Nat) := unit 0 0 (bare n)
def stage (n : Nat) := psi z (arg (bare n)) z

theorem expansion (n : Nat) : expand roof.1 n = points n := by
  have hp : par roof.1 (TRIO.srow roof.1 (roof.1.length-1)) (roof.1.length-1) = some 4 := by decide
  rw [expand_eq_gexp _ _ (by decide) (by decide) hp]
  change TRIO.gexp roof.1 4 1 0 0 n = _
  have hh (j : Nat) : TRIO.gcopy roof.1 4 1 0 0 j = [(1,1,1)] := by
    simp [TRIO.gcopy,List.range'_succ];decide
  have he : (List.range n).flatMap (fun _ => [(1,1,1)]) = tags 1 0 n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ,List.flatMap_append,ih,tags,tags,List.replicate_succ'];rfl
  simp only [TRIO.gexp,TRIO.gcopies,hh,he,points,unit,form,bare_row];rfl

theorem fs_eq (n : Nat) : fs ceiling (natT n) = stage n := by
  have hc : cof (app threshold (upper one)) = .omega := by decide
  rw [ceiling,(omega_psi _ hc _).2,fs_app _ (by decide : upper one ≠ z),stage,arg,bare_weight,
    upper,show one = app z one by rfl,fs_succ_arg];rfl

theorem stage_ot (n : Nat) : isOT (stage n) = true := by
  rw [← fs_eq];exact (omega_ot (by decide) (by decide) _).1

theorem standard_point (n : Nat) : standard (points n) := by
  rw [← expansion];exact (trio.step roof n).2

theorem empty_read (hs : Sound S) (ho : isOT (psi z (arg S) z) = true) :
    Read 0 0 (form S 0 1) (arg S) := by
  have hr := read (Deep.ground Normal.empty_tree 1) hs (isOT_app_right (isOT_arg ho)) 0
  rw [lift_nil,List.append_nil,app_z_right] at hr
  exact ⟨_,hr,Mountain.total (isOT_arg ho)⟩

theorem append_form (S : Cargo) : form (S++[([],z)]) = Rise.append (form S) := by
  funext r d
  simp [form,Rise.append,Mountain.row_snoc,box,lift_nil]

theorem arg_next (S : Cargo) : arg (S++[([],z)]) = app (arg S) Lift.W := by
  rw [arg,Mountain.weight_snoc,← app_assoc];rfl

theorem bare_succ (n : Nat) : bare (n+1) = bare n ++ [([],z)] := List.replicate_succ'

theorem family (g : T) (n : Nat) : Rise.Family g (arg (bare n)) (form (bare n)) := by
  induction n with
  | zero =>
    change Rise.Family g (app threshold z) _
    rw [app_z_right]
    refine ⟨Fan.mass_one (by decide),by decide,?_⟩
    intro r d
    simpa [form,bare,row] using Peak.run g r d
  | succ n ih =>
    have ho := stage_ot (n+1)
    have ht := initial (bare_bundle (n+1)).sound ho
    rw [bare_succ,append_form,arg_next] at ht ⊢
    rw [stage,bare_succ,arg_next] at ho
    exact ih.extend (copies (bare_bundle n).sound) ho ht

theorem point_step (n k : Nat) :
    expand (points (n+1)) (k+1) = points n ++ Rise.chain (form (bare n)) 1 0 k := by
  have he := expand_unit (bare_bundle n).sound [] 0 0 (k+1)
  rw [List.nil_append,List.nil_append,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map] at he
  rw [points,bare_succ,unit,append_form,Rise.append]
  simpa [points,unit,Rise.chain,Nat.add_comm,Nat.add_left_comm] using he

theorem point_tree (n : Nat) : Tree (points n) (stage n) := by
  induction n with
  | zero => simpa [points,stage,unit,form,arg,bare,row,weight,top,Fan.summit] using Weak.fan_base.tree
  | succ n ih =>
    have hh := family (arg (bare n)) n
    have hs := standard_point (n+1)
    have hr := (empty_read (bare_bundle (n+1)).sound (stage_ot _)).roots hs (stage_ot _)
    have hb := Fan.read_base (empty_read (bare_bundle n).sound (stage_ot _)) ih hh.mass.mem
    have he : stage (n+1) = Rise.value (arg (bare n)) := by rw [stage,bare_succ,arg_next];rfl
    change Roots (points (n+1)) (stage (n+1)) at hr
    rw [he] at hr ⊢
    exact Rise.tree hh hb hs (by simp [points,unit]) hr (point_step n)

theorem roof_tree : Tree roof.1 ceiling := by
  have he : evaluate roof.1 = ceiling := by decide
  have ha : Atomic roof.1 := by
    refine ⟨by decide,?_⟩
    intro i hi hl
    change i < 6 at hl
    interval_cases i <;> decide
  have hr : Roots roof.1 ceiling := by
    rw [← he,Weak.atomic_root ha roof.2.1 roof.2.2]
    exact Forest.atom (consistent roof.2.1 roof.2.2) ha roof.2.1 roof.2.2
      (by rw [← Weak.atomic_root ha roof.2.1 roof.2.2,he];decide)
  apply Woods.by_fs roof.2 hr (by decide)
  intro n
  rw [expansion,fs_eq]
  exact point_tree n

#print axioms roof_tree
#print axioms family
#print axioms point_tree
end AfterPeak
end Ytosk.Inverse.Grove

