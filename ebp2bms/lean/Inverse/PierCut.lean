import Inverse.PierTree
/-! # A complete inverse and SRO search through psi_0(psi_omega(Omega_1) + psi_1(psi_omega(Omega_1))) -/
namespace Ytosk.Inverse.PierCut
open T Relation Forest Graft Witness
open Stack (Tree Roots)
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {M : Mat} {A : trio.State} {a : exbOT.State}


def ceiling := Pier.ceiling Pier.endArg

theorem start : Pier.Start Beacon.summit.1 Pier.endArg := by
  have ha : Atomic Beacon.summit.1 := by
    rw [Beacon.summit_eq]
    refine ⟨by decide,?_⟩
    intro i hi hl;change i < 3 at hl;interval_cases i <;> decide
  refine ⟨⟨⟨ha,Beacon.summit_tree,by decide,?_⟩,rfl⟩,le_rfl,?_⟩
  · change ∀ q ∈ [Pier.endArg], Om one ≤ q
    intro q hq;rw [List.mem_singleton.mp hq];decide
  change ∀ q ∈ [Pier.endArg], Low.part Pier.endArg ≤ q
  intro q hq;rw [List.mem_singleton.mp hq];decide

def summit : trio.State := ⟨Pier.limit Beacon.summit.1,by
  have h0 := std_take (Std.exp 1 Std.sro) 3 (by decide)
  have h1 := std_take (Std.exp 2 h0) 4 (by decide)
  have h2 := std_take (Std.exp 2 h1) 4 (by decide)
  have h3 := std_take (Std.exp 2 h2) 4 (by decide)
  have h4 := std_take (Std.exp 2 h3) 4 (by decide)
  have h5 := std_take (Std.exp 2 h4) 4 (by decide)
  have h6 := std_take (Std.exp 2 h5) 4 (by decide)
  have h7 := std_take (Std.exp 2 h6) 4 (by decide)
  have h8 := std_take (Std.exp 2 h7) 6 (by decide)
  exact ⟨std_take (Std.exp 2 h8) 6 (by decide),by decide⟩⟩

theorem summit_eq : summit.1 = Beacon.summit.1 ++ Pier.tailM := Pier.form _
theorem summit_tree : Stack.Tree summit.1 ceiling := Pier.tree start summit.2
theorem full_range : Low.Range highM.1 summit.1 := Beacon.full_range.trans (Pier.full_range start summit.2)

def path := [1,1,2,2,2,2,1,1,2,2,1,1,2,1,2,2,1]

def segment := summit_tree.cut

theorem domain (a : exbOT.State) :
    segment.Below a ↔ readTerm a.1 ≤ ceiling := by
  change readTerm a.1 ≤ evaluate summit.1 ↔ _
  rw [summit_tree.eval]

theorem includes {A : trio.State} (h : Beacon.segment.Inside A) : segment.Inside A := by
  have he : TRIO.seqlex Beacon.summit.1 summit.1 := by
    rw [summit_eq];exact TRIO.seqlex_prefix (by decide) _
  exact h.trans (BMRank.rank_lt_iff.mp (Peel.lex.mpr he)).to_reflTransGen

theorem contains_high : segment.Inside highM := includes Beacon.contains_high

theorem extends_beacon {a : Term} (h : Beacon.segment.run? a = some M) :
    segment.run? a = some M := by
  obtain ⟨⟨A,e,ha⟩,hv⟩ := Beacon.segment.run_iff.mp h
  exact segment.run_iff.mpr ⟨⟨A,e,includes ha⟩,hv⟩

theorem run_top : segment.run? (writeTerm ceiling) = some summit.1 := by
  refine segment.run_iff.mpr ⟨⟨segment.last,rfl,.refl⟩,?_⟩
  rw [read_write]; exact Tower.val summit_tree

def goals := segment.goals contains_high
  "extended Buchholz through psi_0(psi_omega(Omega_1) + psi_1(psi_omega(Omega_1)))"
  "拡張ブーフホルツの psi_0(psi_w(W_1) + psi_1(psi_w(W_1))) 以下"
  "standard BM4 matrices through (000)(111)(210)(110)(221)(310)"
  "(000)(111)(210)(110)(221)(310) 以下の標準行列 (BM4)"

def goalsAll := segment.goalsAll contains_high goals.sourceEn goals.sourceJa

theorem run_iff {a : Term} : segment.run? a = some M ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex summit.1 M ∧ Val M (readTerm a) :=
  segment.run_lex contains_high

open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal

theorem rank_val (a : segment.terms.State) :
    Rewrite.rank (bmsAllL_wf 2) (segment.toAll a) = Term.val a.1.1 :=
  segment.rank_val_all a

theorem run_iff_rank (a : exbOT.State) (A : trio.State)
    (h : readTerm a.1 ≤ ceiling ∨ ¬ TRIO.seqlex summit.1 A.1) :
    segment.run? a.1 = some A.1 ↔ Rewrite.rank (bmsAllL_wf 2) (embed A) = Term.val a.1 :=
  segment.run_iff_rank a A (h.imp (domain a).mpr (segment.inside_iff contains_high A).mpr)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem route_checked : Search.route summit.1 ceiling SRO path = true := by decide

theorem succeeds (x : segment.terms.State) :
    ∃ k, search x.1 k = some (segment.convert x).1.1 := by
  have hc : Search.route segment.last.1 (evaluate segment.last.1) SRO path = true := by
    change Search.route summit.1 (evaluate summit.1) _ _ = true
    rw [summit_tree.eval]; exact route_checked
  exact (Search.traverse segment x contains_high .sro hc).2

theorem agrees (ha : readTerm a.1 ≤ ceiling) :
    ∃ k, ∀ l ≥ k, search a l = some (Common.convert a).1 := by
  let x : segment.terms.State := ⟨a,(domain a).mpr ha⟩
  obtain ⟨k,hk⟩ := succeeds x
  have he : Common.convert a = (segment.convert x).1 :=
    (Common.agrees_with_cut segment (segment.run_spec x)).2
  refine ⟨k,fun l hl => ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [he]
  exact searchFrom_mono hk d

theorem search_iff (ha : readTerm a.1 ≤ ceiling) :
    (∃ k, search a k = some M) ↔ segment.run? a.1 = some M := by
  let x : segment.terms.State := ⟨a,(domain a).mpr ha⟩
  obtain ⟨k,hk⟩ := succeeds x
  have he : segment.run? a.1 = some (segment.convert x).1.1 := segment.run_spec x
  rw [he,Option.some.injEq]
  exact ⟨fun ⟨_,h⟩ => Search.stable hk h,fun h => ⟨k,h ▸ hk⟩⟩

theorem exact_below (ha : readTerm a.1 ≤ ceiling) : Search.Exact a := by
  obtain ⟨k,hk⟩ := agrees ha
  exact ⟨k,_,hk k le_rfl,segment.rank_of_run ((search_iff ha).mp ⟨_,hk k le_rfl⟩)⟩

theorem test_below (h : Criterion.Hit a A) (ha : readTerm a.1 ≤ ceiling) :
    Criterion.Test a A := by
  refine Criterion.of_exact ((bm4_rank A).trans ((run_iff_rank a A (.inl ha)).mp
    ((search_iff ha).mp h))) ?_
  intro b hb
  exact exact_below (((read_lt _ _).mpr hb).le.trans ha)

theorem exact_iff : Complete ↔ ∀ a : exbOT.State, ceiling < readTerm a.1 → Search.Exact a := by
  constructor
  · intro h a _
    obtain ⟨k,hk⟩ := Search.complete_iff.mp h a
    exact ⟨k,_,hk,(bm4_rank _).symm.trans (Common.rank_convert ((Common.convert_iff.mp h).1 _))⟩
  intro h
  apply Beacon.exact_iff.mpr
  intro a _
  rcases le_or_gt (readTerm a.1) ceiling with hl|hl
  · exact exact_below hl
  exact h a hl




theorem run_tower (n : Nat) :
    segment.run? (writeTerm (Pier.tower Pier.endArg n)) = some (expand summit.1 n) := by
  refine segment.run_iff.mpr ⟨⟨trio.step summit n,rfl,.single ⟨by change summit.1 ≠ [];decide,n,rfl⟩⟩,?_⟩
  rw [read_write]
  exact Tower.val (Pier.child start summit.2 n)

theorem rank_inverse_iff_above : Complete ↔ segment.Above :=
  segment.rank_inverse_iff_above contains_high

#print axioms rank_val
#print axioms search_iff
#print axioms exact_iff
#print axioms run_tower
#print axioms full_range
#print axioms rank_inverse_iff_above
end Ytosk.Inverse.PierCut
