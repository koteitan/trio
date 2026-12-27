import Inverse.NormalRidge
/-! # A complete inverse and SRO search through psi_0(Omega_omega + psi_1(Omega_omega)) -/
namespace Ytosk.Inverse.Ridge
open T Relation Forest Graft Witness
open Stack (Tree Roots)
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {M : Mat} {A : trio.State} {a : exbOT.State}

theorem summit_tree : Tree summit.1 (ceiling Lift.W) := tree high

def segment := summit_tree.cut

theorem domain (a : exbOT.State) :
    segment.Below a ↔ readTerm a.1 ≤ ceiling Lift.W := by
  change readTerm a.1 ≤ evaluate summit.1 ↔ _
  rw [summit_tree.eval]

theorem includes {A : trio.State} (h : After.segment.Inside A) : segment.Inside A := by
  have he : TRIO.seqlex After.summit summit.1 := by
    change TRIO.seqlex [(0,0,0),(1,1,1),(1,1,0),(2,2,0),(3,3,0),(2,1,0)]
      [(0,0,0),(1,1,1),(1,1,0),(2,2,1)]
    simp [TRIO.seqlex,TRIO.collt]
  exact h.trans (BMRank.rank_lt_iff.mp (Peel.lex.mpr he)).to_reflTransGen

theorem contains_high : segment.Inside highM := includes After.contains_high

theorem extends_after {a : Term} (h : After.segment.run? a = some M) :
    segment.run? a = some M := by
  obtain ⟨⟨A,e,ha⟩,hv⟩ := After.segment.run_iff.mp h
  exact segment.run_iff.mpr ⟨⟨A,e,includes ha⟩,hv⟩

theorem run_top : segment.run? (writeTerm (ceiling Lift.W)) = some summit.1 := by
  refine segment.run_iff.mpr ⟨⟨segment.last,rfl,.refl⟩,?_⟩
  rw [read_write]; exact Tower.val summit_tree

def goals := segment.goals contains_high
  "extended Buchholz through psi_0(Omega_omega + psi_1(Omega_omega))"
  "拡張ブーフホルツの psi_0(W_w + psi_1(W_w)) 以下"
  "standard BM4 matrices through (000)(111)(110)(221)"
  "(000)(111)(110)(221) 以下の標準行列 (BM4)"

def goalsAll := segment.goalsAll contains_high goals.sourceEn goals.sourceJa

theorem run_iff {a : Term} : segment.run? a = some M ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex summit.1 M ∧ Val M (readTerm a) :=
  segment.run_lex contains_high

open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal

theorem rank_val (a : segment.terms.State) :
    Rewrite.rank (bmsAllL_wf 2) (segment.toAll a) = Term.val a.1.1 :=
  segment.rank_val_all a

theorem run_iff_rank (a : exbOT.State) (A : trio.State)
    (h : readTerm a.1 ≤ ceiling Lift.W ∨ ¬ TRIO.seqlex summit.1 A.1) :
    segment.run? a.1 = some A.1 ↔ Rewrite.rank (bmsAllL_wf 2) (embed A) = Term.val a.1 :=
  segment.run_iff_rank a A (h.imp (domain a).mpr (segment.inside_iff contains_high A).mpr)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem route_checked : Search.route summit.1 (ceiling Lift.W) SRO path = true := by decide

theorem succeeds (x : segment.terms.State) :
    ∃ k, search x.1 k = some (segment.convert x).1.1 := by
  have hc : Search.route segment.last.1 (evaluate segment.last.1) SRO path = true := by
    change Search.route summit.1 (evaluate summit.1) _ _ = true
    rw [summit_tree.eval]; exact route_checked
  exact (Search.traverse segment x contains_high .sro hc).2

theorem agrees (ha : readTerm a.1 ≤ ceiling Lift.W) :
    ∃ k, ∀ l ≥ k, search a l = some (Common.convert a).1 := by
  let x : segment.terms.State := ⟨a,(domain a).mpr ha⟩
  obtain ⟨k,hk⟩ := succeeds x
  have he : Common.convert a = (segment.convert x).1 :=
    (Common.agrees_with_cut segment (segment.run_spec x)).2
  refine ⟨k,fun l hl => ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [he]
  exact searchFrom_mono hk d

theorem search_iff (ha : readTerm a.1 ≤ ceiling Lift.W) :
    (∃ k, search a k = some M) ↔ segment.run? a.1 = some M := by
  let x : segment.terms.State := ⟨a,(domain a).mpr ha⟩
  obtain ⟨k,hk⟩ := succeeds x
  have he : segment.run? a.1 = some (segment.convert x).1.1 := segment.run_spec x
  rw [he,Option.some.injEq]
  exact ⟨fun ⟨_,h⟩ => Search.stable hk h,fun h => ⟨k,h ▸ hk⟩⟩

theorem exact_below (ha : readTerm a.1 ≤ ceiling Lift.W) : Search.Exact a := by
  obtain ⟨k,hk⟩ := agrees ha
  exact ⟨k,_,hk k le_rfl,segment.rank_of_run ((search_iff ha).mp ⟨_,hk k le_rfl⟩)⟩

theorem test_below (h : Criterion.Hit a A) (ha : readTerm a.1 ≤ ceiling Lift.W) :
    Criterion.Test a A := by
  refine Criterion.of_exact ((bm4_rank A).trans ((run_iff_rank a A (.inl ha)).mp
    ((search_iff ha).mp h))) ?_
  intro b hb
  exact exact_below (((read_lt _ _).mpr hb).le.trans ha)

theorem exact_iff : Complete ↔ ∀ a : exbOT.State, ceiling Lift.W < readTerm a.1 → Search.Exact a := by
  constructor
  · intro h a _
    obtain ⟨k,hk⟩ := Search.complete_iff.mp h a
    exact ⟨k,_,hk,(bm4_rank _).symm.trans (Common.rank_convert ((Common.convert_iff.mp h).1 _))⟩
  intro h
  apply After.exact_iff.mpr
  intro a _
  rcases le_or_gt (readTerm a.1) (ceiling Lift.W) with hl|hl
  · exact exact_below hl
  exact h a hl


theorem run_stairs (n : Nat) :
    segment.run? (writeTerm (Low.val Lift.W (Om (natT (n+2))))) =
      some (highM.1 ++ Levels.stairs (n+2)) := by
  refine segment.run_iff.mpr ⟨⟨step (n+2),step_mat _,.single ⟨by change summit.1 ≠ [];decide,n+2,rfl⟩⟩,?_⟩
  rw [read_write]
  exact Tower.val (Normal.stair_tree high n)

theorem run_child (k n : Nat) :
    segment.run? (writeTerm (Low.val Lift.W (Levels.towerAt k (n+1)))) =
      some (child k (n+1)).1 := by
  have ht : segment.Inside (child k (n+1)) := by
    have hh : (step (k+3)).1 ≠ [] := by rw [step_mat];simp [show highM.1 ≠ [] by decide]
    exact ReflTransGen.trans (.single ⟨hh,n+1,rfl⟩) (.single ⟨by change summit.1 ≠ [];decide,k+3,rfl⟩)
  refine segment.run_iff.mpr ⟨⟨_,rfl,ht⟩,?_⟩
  rw [read_write,← Levels.stair_fs,← child_fs]
  exact evaluate_val (child k (n+1)).2.1 (child k (n+1)).2.2

theorem rank_inverse_iff_above : Complete ↔ segment.Above :=
  segment.rank_inverse_iff_above contains_high

#print axioms rank_val
#print axioms search_iff
#print axioms exact_iff
#print axioms run_stairs
#print axioms run_child
#print axioms rank_inverse_iff_above
end Ytosk.Inverse.Ridge
