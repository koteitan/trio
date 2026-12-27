import Inverse.LocateExponents
import Googology.Trans.BMS.ExBuchholz.RankVal

/-! # Reading the one-row embedding by two zero-row extensions -/
namespace Ytosk.Inverse.Index
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
variable {M N P : Mat} {j i n d : Nat} {a b s : T} {α β γ : Term}

def padded (l : (bmsL 0).State) := (bmsL_homSucc 1).map ((bmsL_homSucc 0).map l)
def primitive (m : List Nat) : Mat := m.map fun i => (i,0,0)
def Aligned (m : List Nat) := ∃ l : (bmsL 0).State, l.1 = m.map (fun i => [i]) ∧
  ∃ D : trio.State, toL D.1 = (padded l).1

theorem padded_step (l : (bmsL 0).State) (n : Nat) :
    padded ((bmsL 0).step l n) = (bmsL 2).step (padded l) n := by
  rw [padded,(bmsL_homSucc 0).map_step,(bmsL_homSucc 1).map_step];rfl

theorem aligned (h : AllNil α) (ho : Term.OT α) : Aligned (unread 0 α) := by
  apply reach_gen Aligned _ _ (col_unread α h 0) (by rw [read_unread α h 0];exact ho)
  · rintro m hc ⟨l,he,D,hd⟩ n
    refine ⟨(bmsL 0).step l n,?_,trio.step D (n+1),?_⟩
    · change expandRL 1 n l.1 = _
      rw [he,expandRL_one _ _ hc]
    rw [padded_step]
    have hh : toL (trio.step D (n+1)).1 = expandRL 3 n (toL D.1) :=
      congrArg Subtype.val (expand_bridge D.2.1 n)
    rw [hh,hd];rfl
  intro n
  let D : trio.State := ⟨[(0,0,0),(1,1,0)],Locate.accepts_iff.mp (by decide)⟩
  refine ⟨(bmsLStd 0).gen n,rfl,trio.step D (n+1),?_⟩
  have he : toL (trio.step D (n+1)).1 = expandRL 3 n (toL D.1) :=
    congrArg Subtype.val (expand_bridge D.2.1 n)
  rw [he,padded,← step_gen_eq, (bmsL_homSucc 1).map_step]
  rfl

theorem primitive_spec (h : AllNil α) (ho : Term.OT α) :
    ∃ D : trio.State, D.1 = primitive (unread 0 α) ∧
      Rewrite.rank (bmsAllL_wf 2) (embed D) = Term.val α := by
  obtain ⟨l,he,D,hd⟩ := aligned h ho
  refine ⟨D,?_,?_⟩
  · apply toL_injective
    rw [hd]
    change zeroRow (zeroRow l.1) = _
    rw [he]
    simp [zeroRow,List.map_map,toL,primitive,Function.comp_def,colL]
  have hh : embed D = (bmsLHomAll 2).map (padded l) := Subtype.ext hd
  rw [hh]
  refine (rank_bmsAllL_of_bmsL 2 (padded l)).trans ?_
  refine (rank_zeroRow 1 ((bmsL_homSucc 0).map l)).trans ?_
  refine (rank_zeroRow 0 l).trans ?_
  rw [show (bmsLRankEval 0).val l = Term.val (read 0 (l.1.map (fun c => c.head!))) from rank_bmsL_zero l,he]
  simp [List.map_map,Function.comp_def,read_unread _ h]

theorem small (h : AllNil α) : α < te0 := by
  simpa only [read_unread _ h] using read_lt_e0 0 (unread 0 α)

theorem low (h : AllNil α) : readTerm α < Fan.ceiling :=
  ((read_lt _ _).mpr (small h)).trans (by decide : readTerm te0 < Fan.ceiling)

theorem primitive_tree (h : AllNil α) (ho : Term.OT α) :
    Stack.Tree (primitive (unread 0 α)) (readTerm α) := by
  obtain ⟨D,he,hr⟩ := primitive_spec h ho
  let a : exbOT.State := ⟨α,ho,(read_lt _ _).mp ((low h).trans (by decide : Fan.ceiling < Om one))⟩
  have hh := (Fan.run_iff_rank a D (.inl (low h).le)).mpr hr
  obtain ⟨_,_,hi,hv⟩ := Fan.run_iff.mp hh
  have ht := Fan.summit_tree.path Fan.summit rfl ((Fan.segment.inside_iff Fan.contains_high D).mpr hi)
  rw [← he,← show evaluate D.1 = readTerm α from val_unique (evaluate_val D.2.1 D.2.2) hv]
  exact ht

#print axioms primitive_tree
end Ytosk.Inverse.Index
