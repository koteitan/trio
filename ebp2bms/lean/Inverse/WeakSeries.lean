import Inverse.WeakHigher

/-! # A series of copies at a clean boundary -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

open BMRank (rank Correct)
variable {A B D : trio.State}

namespace Blocks
open Copies (Prefix)
variable {R N S : Mat} {m k : Nat}
open Copies (Block)
open Low (part)
open Upper (threshold)
open Levels (Seat node)
variable {ρ : Valn}



open Upper (Bound)
open Googology.Notation.ExBuchholz

def series (P R : Mat) (n : Nat) := P ++ (List.range n).flatMap (fun _ => R)

theorem series_succ (P R : Mat) (n : Nat) : series P R (n+1) = series P R n ++ R := by
  simp [series,List.range_succ,List.append_assoc]

theorem repeat_step (h : Block R) (P : Mat) (n : Nat) :
    expand (P ++ R ++ [(2,0,0)]) n = series P R n := by
  let N := P ++ R ++ [(2,0,0)]
  have hh : N.length = P.length+R.length+1 := by simp [N,Nat.add_assoc]
  have hu : N.length-1 = (P++R).length := by simp [N]
  have hc : col N (P++R).length = (2,0,0) := Blocks.col_right _ [(2,0,0)] 0
  have ht : TRIO.srow N (N.length-1) = 0 := by
    unfold TRIO.srow; rw [hu,← entry_eq,← entry_eq,e1_of_col hc,e2_of_col hc]; rfl
  have := h.pos
  have hp : par N (TRIO.srow N (N.length-1)) (N.length-1) = some P.length := by
    rw [ht,hu,par0_spec,e0_of_col hc]
    refine ⟨by simp;omega,?_,?_⟩
    · rw [← entry_take _ _ (by simp;omega : P.length < (P++R).length),
        show N.take (P++R).length = P++R from List.take_left]
      exact (show entry (P ++ R) 0 (P.length+0) < 2 by
        rw [Blocks.ent_right,e0_of_col h.head];decide)
    intro i hi hi'
    rw [← entry_take _ _ hi',show N.take (P++R).length = P++R from List.take_left]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi.le
    rw [List.length_append] at hi'
    rw [Blocks.ent_right];exact h.rest j (by omega) (by omega)
  have hz : ¬ (TRIO.entry N 0 (N.length-1) = 0 ∧ TRIO.entry N 1 (N.length-1) = 0 ∧
      TRIO.entry N 2 (N.length-1) = 0) := by rw [hu,← entry_eq,e0_of_col hc]; simp
  have ht' : N.take P.length = P := by simp [N,List.append_assoc]
  change expand N n = _
  rw [expand_eq_gexp N n (by omega) hz hp,ht,if_neg (by decide),if_neg (by decide),
    TRIO.gexp,ht',show N.length-1-P.length = R.length by omega,TRIO.gcopies,series]
  simp only [N,Low.same_copy]

structure Exact (R : Mat) (t : T) : Prop where
  rule : Rule R threshold
  append : ∀ {A b}, Edge R A → Base A.1 b → Base (A.1 ++ R) (app b (part t))

variable (f : Exact R t)
include f

theorem iterate (h : Edge R A) (s : Base A.1 b) (n : Nat) :
    ∃ B : trio.State, B.1 = series A.1 R n ∧ Edge R B ∧ Base B.1 (Low.arg b t n) := by
  induction n with
  | zero =>
    simp only [series,List.range_zero,List.flatMap_nil,List.append_nil,Low.arg,mulT,app_z_right]
    exact ⟨A,rfl,h,s⟩
  | succ n ih =>
    obtain ⟨B,hb,g,sc⟩ := ih
    rw [series_succ,← hb,Low.arg_succ]
    exact ⟨cap f.rule g,rfl,next f.rule g,f.append g sc⟩

theorem line_tree (h : Edge R A) (s : Base A.1 b) (n : Nat) :
    Tree (series A.1 R n) (psi z (Low.arg b t n) z) := by
  obtain ⟨B,hb,_,sc⟩ := iterate f h s n
  rw [← hb];exact sc.tree

theorem at_succ (h : Edge R A) (s : Base A.1 b)
    (hs : standard (A.1 ++ R ++ [(2,0,0)]))
    (hr : Roots (A.1 ++ R ++ [(2,0,0)]) (Low.val b (app t one))) :
    Tree (A.1 ++ R ++ [(2,0,0)]) (Low.val b (app t one)) := by
  let F := Low.val b (app t one)
  have hc : cof F = .omega := Low.val_cof _ _ (cof_succ_arg _ _)
  refine .node (fun n => fs F (natT n)) hs.1 hs.2 hr ?_ ?_ ?_
  · intro n _
    dsimp only [F];rw [repeat_step f.rule.block,Low.succ_fs]
    exact line_tree f h s n
  · exact fun n _ => (Normal.omega_ot hr.ot hc n).2
  intro y hy hl
  obtain ⟨n,he⟩ := fs_cof_omega _ hr.ot hc _ hy hl
  exact ⟨n,he.le⟩

#print axioms iterate
#print axioms at_succ
end Blocks

namespace Quad.End
open Blocks (Edge)

theorem exact_band : Blocks.Exact band bound := by
  refine ⟨rule,?_⟩
  intro A b h s
  have hh : Certified A.1 := by unfold Certified;rw [s.tree.eval];exact s.tree
  have hl := Higher.strong step h hh
  have hs := standard_band h
  have ha := (Blocks.large h.large shape).atomic
  rw [← form] at ha ⊢
  refine ⟨ha,tree h.large s hl (Upper.lower s h.above) hs,?_⟩
  intro q hq
  rw [raw s hl hs,arg,summands_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact s.high q hq
  rw [show q = Low.part bound from List.mem_singleton.mp hq]
  exact Low.part_le _

#print axioms exact_band
end Quad.End
end Ytosk.Inverse.Weak
