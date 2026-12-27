import Inverse.GroveRows

/-! # The diagonal above all finite rows with countable arguments -/
namespace Ytosk.Inverse.Grove.Diagonal
open T Forest Levels Graft
open Groups (liftBy Sound)
open Mountain (box upper)
open Stack (Tree Roots)
open Principal (standard)
open Weak.Upper (threshold)
open AfterPeak (term matrix)
variable {M : Mat} {n : Nat}
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def roof : trio.State := ⟨[(0,0,0),(1,1,1),(2,1,0),(2,0,0),(1,1,1),(2,1,0)],
  Locate.accepts_iff.mp (by decide)⟩

def arg := app threshold (upper (Om one))
def ceiling := psi z arg z

theorem roots : Roots roof.1 ceiling := by
  have he : evaluate roof.1 = ceiling := by decide
  have ha : Atomic roof.1 := by
    refine ⟨by decide,?_⟩
    intro i hi hl
    change i < 6 at hl
    interval_cases i <;> decide
  rw [← he,Weak.atomic_root ha roof.2.1 roof.2.2]
  exact Forest.atom (consistent roof.2.1 roof.2.2) ha roof.2.1 roof.2.2
    (by rw [← Weak.atomic_root ha roof.2.1 roof.2.2,he];decide)

theorem big : cof arg = .big z := by decide

theorem seed : SeedOK z arg z High.ceiling := by
  have hs : Ramp.Soft (app threshold Lift.W) arg := by
    refine ⟨by decide,?_⟩
    intro u c _ _ g hg
    exact .inl (comps_lt High.roots.ot _ (comps_mono (z_le _) hg)).le
  exact hs.seed roots.ot big le_rfl High.roots.ot (by decide)

theorem parent : par (cap High.roof.1 2) 1 High.roof.1.length = some 0 := by decide

def iter (n : Nat) := gamS z arg High.ceiling n

theorem next (n : Nat) : iter (n+1) = psi z (app threshold (upper (iter n))) z := by
  rw [iter,gamS,arg,fs_app _ (by decide : upper (Om one) ≠ z)];rfl

theorem iter_ot (n : Nat) : isOT (iter n) = true := gamS_ot roots.ot big (lt_irrefl' _) seed n

theorem lift (ht : Tree M (iter n)) (hs : standard (High.roof.1 ++ liftBy 2 M)) :
    Tree (High.roof.1 ++ liftBy 2 M) (iter (n+1)) := by
  let S := [(M,iter n)]
  have he : High.roof.1 ++ liftBy 2 M = matrix S := by
    simp [High.roof,matrix,AfterPeak.unit,AfterPeak.form,Peak.top,S,Mountain.row,box]
  have hv : iter (n+1) = term S := by
    rw [next,term,AfterPeak.arg,show Mountain.weight S = upper (iter n) by simp [S,Mountain.weight]]
  rw [he] at hs ⊢
  rw [hv]
  exact AfterPeak.tree (S:=S) (by intro q hq;rw [List.mem_singleton.mp hq];exact ht)
    (hv ▸ iter_ot _) hs

theorem roof_tree : Tree roof.1 ceiling := by
  let H := fun M x => standard M → Tree M x
  refine (Nested.cap_tree (D:=roof) (H:=H) rfl parent big roots seed
    (fun _ => High.roof_tree) (fun j ht hs => lift (n:=j) ht hs)
    (fun E _ _ h _ => h E.2)).1

theorem iter_tree (n : Nat) : Tree (trio.step roof (n+1)).1 (iter n) := by
  induction n with
  | zero => exact High.roof_tree
  | succ n ih =>
    have hs : standard (expand roof.1 (n+2)) := (trio.step roof (n+2)).2
    change Tree (expand roof.1 (n+2)) _
    have he : expand roof.1 (n+2) = High.roof.1 ++ liftBy 2 (expand roof.1 (n+1)) :=
      Pier.cap_step parent roof.2 _
    rw [he] at hs ⊢
    exact lift ih hs

open BMRank (rank Correct)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {B C : trio.State}

theorem roof_gt : rank AfterPeak.roof < rank roof := Peel.lex.mpr (Search.lex_iff.mp (by decide))

def segment := roof_tree.cut

theorem high_lt : rank High.roof < rank roof := Peel.lex.mpr (Search.lex_iff.mp (by decide))

theorem includes (h : High.segment.Inside B) : segment.Inside B :=
  (Locate.inside_rank _ _).mpr ((BMRank.le h).trans high_lt.le)

theorem contains_high : segment.Inside Witness.highM := includes High.contains_high

theorem domain (a : exbOT.State) : segment.Below a ↔ readTerm a.1 ≤ ceiling := by
  change readTerm a.1 ≤ evaluate roof.1 ↔ _
  rw [roof_tree.eval]

theorem run_iff {a : Term} : segment.run? a = some M ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex roof.1 M ∧ Val M (readTerm a) :=
  segment.run_lex contains_high

theorem endpoint : Locate.Endpoint segment := by
  change Locate.roundTrip roof.1 = true
  decide

theorem locate_iff_rank (a : exbOT.State) (C : trio.State)
    (h : readTerm a.1 ≤ ceiling ∨ ¬ TRIO.seqlex roof.1 C.1) :
    Locate.run a.1 (Locate.budget C.1.length) = some C.1 ↔
    Rewrite.rank (bmsAllL_wf 2) (embed C) = Term.val a.1 :=
  Locate.run_iff.symm.trans (endpoint.iff_rank
    (h.imp (domain a).mpr (segment.inside_iff contains_high C).mpr))

theorem run_top : segment.run? (writeTerm ceiling) = some roof.1 := by
  refine segment.run_iff.mpr ⟨⟨segment.last,rfl,.refl⟩,?_⟩
  rw [read_write];exact Tower.val roof_tree

def goals := segment.goals contains_high
  "extended Buchholz through the (111)(210) extension of the fan"
  "拡張ブーフホルツの記法で (000)(111)(210)(200)(111)(210) の値以下"
  "standard BM4 matrices through (000)(111)(210)(200)(111)(210)"
  "(000)(111)(210)(200)(111)(210) 以下の標準行列 (BM4)"

def goalsAll := segment.goalsAll contains_high goals.sourceEn goals.sourceJa

theorem rank_val (a : segment.terms.State) :
    Rewrite.rank (bmsAllL_wf 2) (segment.toAll a) = Term.val a.1.1 :=
  segment.rank_val_all a

theorem run_iff_rank (a : exbOT.State) (B : trio.State)
    (h : readTerm a.1 ≤ ceiling ∨ ¬ TRIO.seqlex roof.1 B.1) :
    segment.run? a.1 = some B.1 ↔ Rewrite.rank (bmsAllL_wf 2) (embed B) = Term.val a.1 :=
  segment.run_iff_rank a B (h.imp (domain a).mpr (segment.inside_iff contains_high B).mpr)



theorem iter_run (n : Nat) :
    Locate.run (writeTerm (iter n)) (Locate.budget (trio.step roof (n+1)).1.length) =
      some (trio.step roof (n+1)).1 := by
  have hl := BMRank.decrease (B := roof) (A := trio.step roof (n+1))
    ⟨show roof.1 ≠ [] by decide,n+1,rfl⟩
  have hh := endpoint.down ((Locate.inside_rank segment (trio.step roof (n+1))).mpr hl.le)
  rw [Locate.roundTrip,Bool.and_eq_true,decide_eq_true_eq,← Locate.found_bounded] at hh
  rw [← (iter_tree n).eval]
  apply Locate.found_bounded.mp
  rw [read_write];exact hh.2

theorem rows_below (S : Mountain.Cargo) (h : Sound S)
    (hs : standard (matrix S)) :
    rank (⟨matrix S,hs⟩ : trio.State) < rank roof := by
  apply Peel.lex.mpr
  change TRIO.seqlex (Fan.summit.1 ++ Mountain.row 1 0 S)
    (Fan.summit.1 ++ [(1,1,1),(2,1,0)])
  rw [TRIO.seqlex_append_cancel]
  cases S with
  | nil => exact Search.lex_iff.mp (by decide)
  | cons m S =>
    obtain ⟨M,x⟩ := m
    have ht : Tree M x := h _ List.mem_cons_self
    rw [Mountain.row_cons,box,List.cons_append]
    refine .inr ⟨rfl,?_⟩
    cases M with
    | nil =>
      cases S with
      | nil => exact Search.lex_iff.mp (by decide)
      | cons => exact .inl (by change TRIO.collt (1,1,1) (2,1,0);simp [TRIO.collt])
    | cons c M =>
      have hc := Principal.head (⟨_,ht.data.1,ht.data.2.1⟩ : trio.State)
      change c = (0,0,0) at hc
      subst c
      exact .inl (by change TRIO.collt (2,0,0) (2,1,0);simp [TRIO.collt])

theorem row_rank (S : Mountain.Cargo) (h : Sound S) (ho : isOT (term S) = true)
    (hs : standard (matrix S)) :
    Rewrite.rank (bmsAllL_wf 2) (embed (⟨_,hs⟩ : trio.State)) = Term.val (writeTerm (term S)) := by
  have ht := AfterPeak.tree h ho hs
  let B : trio.State := ⟨_,hs⟩
  exact (bm4_rank B).symm.trans
    ((BMRank.of_tree (A:=B) (by unfold Certified;rw [ht.eval];exact ht)).2.trans
      (congrArg BMRank.value ht.eval))

theorem row_run (S : Mountain.Cargo) (h : Sound S) (ho : isOT (term S) = true)
    (hs : standard (matrix S)) :
    Locate.run (writeTerm (term S)) (Locate.budget (matrix S).length) = some (matrix S) := by
  let B : trio.State := ⟨_,hs⟩
  have hh := endpoint.down ((Locate.inside_rank segment B).mpr (rows_below S h hs).le)
  rw [Locate.roundTrip,Bool.and_eq_true,decide_eq_true_eq,← Locate.found_bounded] at hh
  apply Locate.found_bounded.mp
  rw [read_write,← (AfterPeak.tree h ho hs).eval]
  exact hh.2

theorem complete_above : Complete ↔
    ∀ B, Earlier B → Weak.Blocks.Pending Peak.rule B → rank roof < rank B → Correct B := by
  rw [Peak.rank_iff]
  refine ⟨fun f B ih h _ => f B ih h,fun f B ih h => ?_⟩
  rcases le_or_gt (rank B) (rank roof) with hl|hl
  · exact BMRank.of_tree (roof_tree.path roof rfl ((Locate.inside_rank segment B).mpr hl))
  exact f B ih h hl

#print axioms complete_above
#print axioms iter_run
#print axioms row_rank
#print axioms row_run
#print axioms locate_iff_rank
#print axioms run_iff
#print axioms goalsAll
#print axioms rank_val
end Ytosk.Inverse.Grove.Diagonal

