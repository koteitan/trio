import Inverse.DeepBase
import Inverse.LocateExamples

/-! # An initial segment through a second marker at level three -/
namespace Ytosk.Inverse.DeepCut
open T Levels Forest Deep
open Stack (Tree Roots)
open Normal (Frame feed omega_ot omega_psi block)
open Mountain (weight upper Cargo Between span)
open Climb (spike)
open Pier (endArg)
open Witness (highM)
open BMRank (rank)

def load : Cargo := [([(0,2,0)],node 1 z)]
def arg := app (spike 0) Lift.W
def ceiling := psi z arg z

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def summit : trio.State := ⟨Alternating.summit.1 ++ [(2,2,0),(3,3,1),(4,2,0),(3,3,1)],
  Locate.accepts_iff.mp (by decide)⟩

theorem cargo : Bundle endArg 1 load := by
  have hf : Edge wT z z 1 z :=
    ⟨fun _ _ => by decide,.inl ⟨by decide,by decide,by decide,by decide,
      fun h => (h rfl).elim,fun _ h => ((lt_irrefl _) h).elim⟩⟩
  have h : Body endArg wT 0 [(0,2,0)] (node 1 z) :=
    ((Run.sky (d := 0)).attach Run.nil hf).body
  exact Bundle.nil.more h (by decide) (by decide)

theorem roots : Roots summit.1 ceiling := by
  have ha : Atomic summit.1 := by
    refine ⟨by decide,?_⟩
    intro i hi hl
    change i < 10 at hl
    interval_cases i <;> decide
  have hv : (valuation summit.1).o 0 = ceiling := by decide
  rw [← hv]
  exact Forest.atom (consistent summit.2.1 summit.2.2) ha summit.2.1 summit.2.2 (by rw [hv];decide)

theorem frame : Frame z endArg z 0 arg :=
  ⟨by decide,by decide,by decide,by decide,fun h => (h rfl).elim,
    fun _ _ _ h => (show z ≠ idx 0 by decide) h |>.elim⟩

theorem body (n : Nat) :
    Body endArg (idx 0) 2 (trail 2 0 ++ span 2 1 load (n+1) []) (fs arg (natT (1+n+2))) := by
  obtain ⟨_,hx⟩ := cargo.climb (a := idx 0) (d := 2) (A := trail 2 0)
    (by decide) (by decide) Run.peak (.inl rfl) (n+1)
  rw [arg,fs_app _ (by decide),Mountain.fs_W]
  exact hx.body

theorem solved : Scheme.Solved Beacon.summit.1 (Rep Beacon.summit.1 endArg) summit ceiling := by
  have hn : summit.1 ≠ [] := by decide
  have hc : cof ceiling = .omega := rfl
  have hy : cof arg = .omega := rfl
  apply Front.solve (y := arg) frame (by decide) hn roots hc
  · intro E _ t h ho
    exact (resolve (D := E) Alternating.start.toBase h ho).1
  intro n
  obtain ⟨E,he,hle,hlt⟩ := Between.state (n := n) hn (cargo.between Alternating.summit.1 2 n)
  let j := 1+n+2
  have hj : n < j := by unfold j;omega
  have he' : Front.arg (fs arg (natT j)) = fs arg (natT j) := by
    apply Front.uncut (Normal.omega_pos hy (1+n+1))
    rw [arg,fs_app _ (by decide),Mountain.fs_W]
    exact Mountain.shelf_cut (L := load) (S := []) (r := 0) (s := 1+n+1) (by omega)
  obtain ⟨ho,hh⟩ := omega_ot roots.ot hc j
  refine ⟨E,hle,hlt,fs ceiling (natT j),?_,(Nested.increasing hc hj).le,hh⟩
  rw [ceiling,(omega_psi _ hy _).2,← he'] at ho ⊢
  refine ⟨_,_,?_,body n,frame.replace (omega_ot frame.child (omega_psi _ hy 0).1 j |>.1 |>
    fun h => ?_) (omega_ot (isOT_arg frame.child) hy j).2 ho,rfl⟩
  · rw [he];rfl
  rw [node,(omega_psi _ hy _).2] at h
  exact h

theorem summit_tree : Tree summit.1 ceiling := solved.1

theorem full_range : Low.Range highM.1 summit.1 := by
  apply Beacon.full_range.trans
  intro E hc hp he
  rcases (Criterion.lex_le (A := E) (B := summit) he).eq_or_lt with hh|hh
  · rw [Common.injective hh]
    exact ⟨by unfold Certified;rw [summit_tree.eval];exact summit_tree,by decide⟩
  obtain ⟨B,hb,_,v,hv,ho⟩ := solved.2 E hc.1 hp hh
  exact Deep.range (D := B) Alternating.start.toBase hv ho E hc hp (Criterion.not_lex hb)

open Relation Graft Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
variable {M : Mat} {A : trio.State} {a : exbOT.State}
def path := [1,1,2,2,2,2,1,1,2,2,1,1,2,1,3,2,2,2,2,1,0,1,1,2,0,1,1,2,2,1,0,1,1,2,0,1,1,2,1]

def segment := summit_tree.cut

theorem domain (a : exbOT.State) :
    segment.Below a ↔ readTerm a.1 ≤ ceiling := by
  change readTerm a.1 ≤ evaluate summit.1 ↔ _
  rw [summit_tree.eval]

theorem includes {A : trio.State} (h : AlternatingCut.segment.Inside A) : segment.Inside A := by
  have he : TRIO.seqlex AlternatingCut.summit.1 summit.1 := by
    exact Search.lex_iff.mp (by decide)
  exact h.trans (BMRank.rank_lt_iff.mp (Peel.lex.mpr he)).to_reflTransGen

theorem contains_high : segment.Inside highM := includes AlternatingCut.contains_high

theorem extends_alternating {a : Term} (h : AlternatingCut.segment.run? a = some M) :
    segment.run? a = some M := by
  obtain ⟨⟨A,e,ha⟩,hv⟩ := AlternatingCut.segment.run_iff.mp h
  exact segment.run_iff.mpr ⟨⟨A,e,includes ha⟩,hv⟩

theorem run_top : segment.run? (writeTerm ceiling) = some summit.1 := by
  refine segment.run_iff.mpr ⟨⟨segment.last,rfl,.refl⟩,?_⟩
  rw [read_write]; exact Tower.val summit_tree

def goals := segment.goals contains_high
  "extended Buchholz through psi_0(psi_omega(Omega_2)+Omega_omega)"
  "拡張ブーフホルツの psi_0(psi_w(W_2)+W_w) 以下"
  "standard BM4 matrices through (000)(111)(210)(110)(221)(320)(220)(331)(420)(331)"
  "(000)(111)(210)(110)(221)(320)(220)(331)(420)(331) 以下の標準行列 (BM4)"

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
set_option maxHeartbeats 30000000 in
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
  apply AlternatingCut.exact_iff.mpr
  intro a _
  rcases le_or_gt (readTerm a.1) ceiling with hl|hl
  · exact exact_below hl
  exact h a hl




theorem rank_inverse_iff_above : Complete ↔ segment.Above :=
  segment.rank_inverse_iff_above contains_high

#print axioms rank_val
#print axioms search_iff
#print axioms exact_iff
#print axioms full_range
#print axioms rank_inverse_iff_above
end Ytosk.Inverse.DeepCut

namespace Ytosk.Inverse.Locate.Deep
open T Forest Relation
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {P Q M N : Mat} {a b : exbOT.State} {D E : trio.State} {i j n k : Nat}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem endpoint : Endpoint DeepCut.segment := by
  change roundTrip DeepCut.summit.1 = true
  decide

theorem rank_iff (ha : readTerm a.1 ≤ DeepCut.ceiling ∨ ¬ TRIO.seqlex DeepCut.summit.1 D.1) :
    run a.1 (budget D.1.length) = some D.1 ↔ Rewrite.rank (bmsAllL_wf 2) (embed D) = Term.val a.1 :=
  run_iff.symm.trans (endpoint.iff_rank (ha.imp (DeepCut.domain a).mpr
    (DeepCut.segment.inside_iff DeepCut.contains_high D).mpr))

theorem agrees (ha : readTerm a.1 ≤ DeepCut.ceiling) :
    (∃ k, run a.1 k = some D.1) ↔ ∃ k, search a k = some D.1 :=
  (endpoint.iff_run ((DeepCut.domain a).mpr ha)).trans (DeepCut.search_iff ha).symm

theorem total_below (ha : readTerm a.1 ≤ DeepCut.ceiling) : ∃ D, Hit a D :=
  ⟨_,endpoint.hit ⟨a,(DeepCut.domain a).mpr ha⟩⟩

theorem onto_below (hd : ¬ TRIO.seqlex DeepCut.summit.1 D.1) : ∃ a, Hit a D :=
  roundTrip_iff.mp (endpoint.down ((DeepCut.segment.inside_iff DeepCut.contains_high D).mpr hd))

theorem cofinal (ha : readTerm a.1 ≤ DeepCut.ceiling) (hh : Hit a D) (hr : trio.Rel E D) :
    ∃ b : exbOT.State, exbOT.Rel b a ∧ ∃ C, Hit b C ∧ ReflTransGen trio.Rel E C :=
  endpoint.cofinal ((DeepCut.domain a).mpr ha) hh hr

theorem larger : Complete ↔
    (∀ M, accepts M = true → TRIO.seqlex DeepCut.summit.1 M → roundTrip M = true) ∧
    (∀ a : exbOT.State, DeepCut.ceiling < readTerm a.1 → ∃ D, Hit a D) := by
  rw [complete_iff]
  refine ⟨fun h => ⟨fun M hm _ => descent_iff.mp (onto_iff.mp h.1) M hm,
    fun a _ => h.2 a⟩,?_⟩
  rintro ⟨h,g⟩
  exact ⟨fun D => (em _).elim (fun hh => roundTrip_iff.mp (h _ (accepts_iff.mpr D.2) hh))
    onto_below,fun a => (lt_or_ge _ _).elim (g a) total_below⟩

#print axioms rank_iff
#print axioms larger
end Ytosk.Inverse.Locate.Deep
