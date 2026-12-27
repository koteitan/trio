import Inverse.CanopyStep
import Inverse.GroveConvert

/-! # The diagonal at (000)(111)(210)(210) -/
namespace Ytosk.Inverse.Canopy
open T Forest Levels Graft
open Groups (liftBy Sound)
open Mountain (upper Cargo)
open Stack (Tree Roots)
open Principal (standard)
open BMRank (rank)
open Grove.Diagonal (Sorted below_arg)

variable {A B D : trio.State} {S : Cargo} {M N P : Mat} {x y : T}

def stem : Mat := [(0,0,0),(1,1,1),(2,1,0)]
def roof : trio.State := ⟨stem ++ [(2,1,0)], Locate.accepts_iff.mp (by decide)⟩
def ceiling := psi z (fruit (Om one)) z
def origin := psi z (Ramp.prior 0) z
def iter (n : Nat) := gamS z (fruit (Om one)) origin n

theorem parent : par roof.1 1 stem.length = some 0 := by decide
theorem roof_eval : evaluate roof.1 = ceiling := by decide
theorem ceiling_ot : isOT ceiling = true := by decide
theorem big : cof (fruit (Om one)) = .big z := by decide

theorem seed : SeedOK z (fruit (Om one)) z origin := by
  have hs : Ramp.Soft (Ramp.prior 0) (fruit (Om one)) := by
    refine ⟨by decide,?_⟩
    intro u c _ _ g hg
    exact .inl (comps_lt (Ramp.prior_root 0) _ (comps_mono (z_le _) hg)).le
  exact hs.seed ceiling_ot big le_rfl (Ramp.prior_root 0) (by decide)

theorem next (n : Nat) : iter (n+1) = psi z (fruit (iter n)) z := by
  rw [iter,gamS];rfl

theorem iter_ot (n : Nat) : isOT (iter n) = true :=
  gamS_ot ceiling_ot big (lt_irrefl' _) seed n

theorem below_iter (ho : isOT x = true) (hl : x < ceiling) : ∃ n, x < iter n := by
  have hn : fruit (Om one) ≠ z := by decide
  have hd : DiagAt z (fruit (Om one)) z ceiling := .here hn big (lt_irrefl' _)
  obtain ⟨i,hi⟩ := fs_cof_omega _ ceiling_ot hd.cof_omega _ ho hl
  have hh := hd.fs_le_fsD (Interval.gam_lower big origin (le_refl i))
  rw [ceiling,fsD_here hn big] at hh
  exact ⟨i+1,hi.trans_le hh⟩

theorem fruit_mono : StrictMono fruit := fun _ _ h =>
  Nested.upper_mono ((app_lt_app_left_iff Lift.W).mpr h)

theorem inner (ho : isOT x = true) (hl : x < ceiling) :
    ∀ q ∈ comps z x, q < fruit x := by
  obtain ⟨n,hn⟩ := below_iter ho hl
  induction n with
  | zero =>
    intro q hq
    exact (below_arg (v := Ramp.prior 0) ho hn q hq).trans_le
      ((show Ramp.prior 0 ≤ fruit z by decide).trans (fruit_mono.monotone (z_le _)))
  | succ n ih =>
    rcases lt_or_ge x (iter n) with he|he
    · exact ih he
    rw [next] at hn
    exact fun q hq => (below_arg ho hn q hq).trans_le (fruit_mono.monotone he)

theorem unit_ot (ht : Tree M x) (hl : x < ceiling) :
    isOT (psi z (fruit x) z) = true := by
  have ho := ht.data.2.2.ot
  have hx := val_lt_Om1 (Tower.val ht)
  have hL : isOT (app Lift.W x) = true := by
    refine isOT_app_of (by decide) ho ?_
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact (head_le_of_lt (hx.trans (by decide : Om one < Lift.W)))
  have hv : app Lift.W x < fruit x := by
    exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,(z_lt_psi _ _ _ : z < Lift.W).trans_le (le_app_self _ _)⟩))
  have hu : isOT (fruit x) = true := by
    refine isOT_psi_iff.mpr ⟨by decide,hL,rfl,z_le _,?_⟩
    rw [comps_app,comps_nil_of_lt_Om ho (hx.trans (by decide : Om one < Lift.W))]
    simp [show comps wT Lift.W = [z] by decide]
    exact (z_lt_psi _ _ _ : z < Lift.W).trans_le (le_app_self _ _)
  refine isOT_psi_iff.mpr ⟨rfl,hu,rfl,z_le _,?_⟩
  intro q hq
  rw [fruit,upper,comps,if_neg (by decide), comps_app] at hq
  simp only [List.mem_append,List.mem_cons,show comps z z = [] from rfl,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|((hh|hh)|hh)
  · exact hv
  · exact ((comps_lt (show isOT (psi z Lift.W z) = true by decide) _ hh).trans_le
      (le_app_self _ _)).trans hv
  · exact inner ho hl q hh
  · exact ((comps_tail_le (by decide : isOT wT = true) (b:=one) le_rfl q hh).trans_lt
      (by decide : one < Lift.W)).trans_le (Mountain.upper_ge _)

def Below (S : Cargo) := ∀ p ∈ S, p.2 < ceiling

theorem good (hp : Positive S) (hl : Below S) (hd : Sorted S) : Good S := by
  refine ⟨hp,?_⟩
  induction S with
  | nil => rfl
  | cons p S ih =>
    obtain ⟨M,x⟩ := p
    obtain ⟨h,hs⟩ := List.pairwise_cons.mp hd
    rw [total_cons]
    refine Arch.prefix_root (unit_ot (hp _ List.mem_cons_self).1 (hl _ List.mem_cons_self))
      (ih (fun p hh => hp p (List.mem_cons_of_mem _ hh))
        (fun p hh => hl p (List.mem_cons_of_mem _ hh)) hs) ?_
    intro q hq
    rw [List.mem_singleton.mp hq]
    cases S with
    | nil => exact z_le _
    | cons p S => exact fruit_mono.monotone (h _ List.mem_cons_self)


theorem below_roof (ht : Tree D.1 x) (hl : x < ceiling) : rank D < rank roof := by
  by_contra! he
  rcases he.eq_or_lt with hh|hh
  · have hd := Common.injective hh
    rw [← ht.eval,← hd,roof_eval] at hl
    exact (lt_irrefl _) hl
  have hv := ht.path D rfl (BMRank.rank_lt_iff.mp hh).to_reflTransGen
  rw [roof_eval] at hv
  exact hl.not_ge ((Woods.tree_lt hv ht).mp hh).le

theorem roof_roots : Roots roof.1 ceiling := by
  have ha : Atomic roof.1 := by
    refine ⟨by decide,?_⟩
    intro i hi hl
    change i < 4 at hl
    interval_cases i <;> decide
  rw [← roof_eval,Weak.atomic_root ha roof.2.1 roof.2.2]
  exact Forest.atom (consistent roof.2.1 roof.2.2) ha roof.2.1 roof.2.2
    (by rw [← Weak.atomic_root ha roof.2.1 roof.2.2,roof_eval]; exact ceiling_ot)

theorem roof_solve (ih : Scheme.Induct Shape roof) : Tree roof.1 ceiling := by
  refine (Nested.cap_tree (D:=roof) (A:=stem) (e:=2) (H:=Shape)
    rfl parent big roof_roots seed ?_ ?_ ih).1
  · exact .tail empty.2 0
  intro j ht
  have hn : expand roof.1 (j+1) ≠ [] := by
    change expand (cap stem 2) (j+1) ≠ []
    rw [Pier.cap_step (A:=stem) (d:=2) parent roof.2]
    simp [stem]
  let S := [(expand roof.1 (j+1),iter j)]
  have he : target S = gamS z (fruit (Om one)) origin (j+1) := by
    change target S = iter (j+1)
    rw [next,target,show total S = _ from total_cons _ _ _,show total [] = z from rfl,app_z_right]
  have hg : Good S := by
    refine ⟨?_,show isOT (target S) = true from he.symm ▸ iter_ot (j+1)⟩
    intro q hq
    rw [List.mem_singleton.mp hq];exact ⟨ht,hn⟩
  change Shape _ (gamS z (fruit (Om one)) origin (j+1))
  rw [← he]
  have hev : trunk S = stem ++ liftBy 2 (expand roof.1 (j+1)) := by
    rw [trunk,show entries 1 0 S = _ from entries_cons _ _ _ _ [],show entries 1 0 [] = [] from rfl,
      List.append_nil];rfl
  rw [← hev]
  exact .full hg (by simp [S])

theorem roof_at (ih : Earlier roof) : Tree roof.1 ceiling := roof_solve (first_step ih)

#print axioms good
#print axioms roof_at
end Ytosk.Inverse.Canopy
