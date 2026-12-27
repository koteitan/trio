import Inverse.RampBase
import Inverse.DeepCut

/-! # A certified interval through the limit of the rising triples -/
namespace Ytosk.Inverse.ClimbCut
open T Levels Forest Ramp
open Stack (Tree Roots)
open Normal (Frame feed omega_ot omega_psi block)
open Mountain (upper)
open Climb (spike ramp)
open Pier (endArg)
open Witness (highM)
open BMRank (rank)

abbrev summit := Climb.summit
abbrev ceiling := Climb.ceiling

theorem first_rep (n : Nat) : Rep Beacon.summit.1 endArg (expand summit.1 (n+2)) (psi z (spike n) z) := by
  obtain ⟨_,h⟩ := rises endArg 1 0 n
  simp only [Nat.zero_add] at h
  have ha : z < idx 0 := by decide
  have hn : endArg < spike n := (show endArg < spike 0 by decide).trans_le (Climb.mono.monotone (Nat.zero_le n))
  have h' := (Run.root (g := endArg) (d := 1) (by decide)).attach h (edge ha hn (Climb.root_ot _))
  rw [Mountain.reset ha hn,feed_eq ha] at h'
  rw [Climb.expand_eq,ramp]
  exact ⟨_,_,h'.body,rfl,rfl⟩

theorem roots : Roots summit.1 ceiling := by
  have ha : Atomic summit.1 := by
    refine ⟨by decide,?_⟩
    intro i hi hl
    change i < 4 at hl
    interval_cases i <;> decide
  have hv : (valuation summit.1).o 0 = ceiling := by decide
  rw [← hv]
  exact Forest.atom (consistent summit.2.1 summit.2.2) ha summit.2.1 summit.2.2 (by rw [hv];exact Climb.ot)

theorem solved : Scheme.Solved Beacon.summit.1 (Rep Beacon.summit.1 endArg) summit ceiling := by
  apply Scheme.solved_seq (by decide) roots Climb.limit
  · intro n
    have hx := Nested.increasing Climb.limit (by omega : n < n+2)
    have ht := (omega_ot Climb.ot Climb.limit (n+2)).2
    dsimp only at hx
    rw [Climb.seq (n+2)] at hx ht
    exact ⟨_,first_rep n,Climb.root_ot n,hx.le,ht⟩
  intro E _ t h ho
  exact (resolve (D := E) Alternating.start.toBase h ho).1

theorem summit_tree : Tree summit.1 ceiling := solved.1

theorem full_range : Low.Range highM.1 summit.1 := by
  apply Beacon.full_range.trans
  intro E hc hp he
  rcases (Criterion.lex_le (A := E) (B := summit) he).eq_or_lt with hh|hh
  · rw [Common.injective hh]
    exact ⟨by unfold Certified;rw [summit_tree.eval];exact summit_tree,by decide⟩
  obtain ⟨B,hb,_,v,hv,ho⟩ := solved.2 E hc.1 hp hh
  exact Ramp.range (D := B) Alternating.start.toBase hv ho E hc hp (Criterion.not_lex hb)

open Relation Graft Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
variable {M : Mat} {A : trio.State} {a : exbOT.State}
def path := [1,1,2,2,2,2,1,1,2,2,1,1,2,1]

def segment := summit_tree.cut

theorem domain (a : exbOT.State) :
    segment.Below a ↔ readTerm a.1 ≤ ceiling := by
  change readTerm a.1 ≤ evaluate summit.1 ↔ _
  rw [summit_tree.eval]

theorem includes {A : trio.State} (h : DeepCut.segment.Inside A) : segment.Inside A := by
  have he : TRIO.seqlex DeepCut.summit.1 summit.1 := by
    exact Search.lex_iff.mp (by decide)
  exact h.trans (BMRank.rank_lt_iff.mp (Peel.lex.mpr he)).to_reflTransGen

theorem contains_high : segment.Inside highM := includes DeepCut.contains_high

theorem extends_deep {a : Term} (h : DeepCut.segment.run? a = some M) :
    segment.run? a = some M := by
  obtain ⟨⟨A,e,ha⟩,hv⟩ := DeepCut.segment.run_iff.mp h
  exact segment.run_iff.mpr ⟨⟨A,e,includes ha⟩,hv⟩

theorem run_top : segment.run? (writeTerm ceiling) = some summit.1 := by
  refine segment.run_iff.mpr ⟨⟨segment.last,rfl,.refl⟩,?_⟩
  rw [read_write]; exact Tower.val summit_tree

def goals := segment.goals contains_high
  "extended Buchholz through psi_0(psi_omega(Omega_omega))"
  "拡張ブーフホルツの psi_0(psi_w(W_w)) 以下"
  "standard BM4 matrices through (000)(111)(210)(111)"
  "(000)(111)(210)(111) 以下の標準行列 (BM4)"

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
  apply DeepCut.exact_iff.mpr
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
end Ytosk.Inverse.ClimbCut

namespace Ytosk.Inverse.Locate.Climb
open T Forest Relation
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {P Q M N : Mat} {a b : exbOT.State} {D E : trio.State} {i j n k : Nat}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem endpoint : Endpoint ClimbCut.segment := by
  change roundTrip ClimbCut.summit.1 = true
  decide

theorem rank_iff (ha : readTerm a.1 ≤ ClimbCut.ceiling ∨ ¬ TRIO.seqlex ClimbCut.summit.1 D.1) :
    run a.1 (budget D.1.length) = some D.1 ↔ Rewrite.rank (bmsAllL_wf 2) (embed D) = Term.val a.1 :=
  run_iff.symm.trans (endpoint.iff_rank (ha.imp (ClimbCut.domain a).mpr
    (ClimbCut.segment.inside_iff ClimbCut.contains_high D).mpr))

theorem agrees (ha : readTerm a.1 ≤ ClimbCut.ceiling) :
    (∃ k, run a.1 k = some D.1) ↔ ∃ k, search a k = some D.1 :=
  (endpoint.iff_run ((ClimbCut.domain a).mpr ha)).trans (ClimbCut.search_iff ha).symm

theorem total_below (ha : readTerm a.1 ≤ ClimbCut.ceiling) : ∃ D, Hit a D :=
  ⟨_,endpoint.hit ⟨a,(ClimbCut.domain a).mpr ha⟩⟩

theorem onto_below (hd : ¬ TRIO.seqlex ClimbCut.summit.1 D.1) : ∃ a, Hit a D :=
  roundTrip_iff.mp (endpoint.down ((ClimbCut.segment.inside_iff ClimbCut.contains_high D).mpr hd))

theorem cofinal (ha : readTerm a.1 ≤ ClimbCut.ceiling) (hh : Hit a D) (hr : trio.Rel E D) :
    ∃ b : exbOT.State, exbOT.Rel b a ∧ ∃ C, Hit b C ∧ ReflTransGen trio.Rel E C :=
  endpoint.cofinal ((ClimbCut.domain a).mpr ha) hh hr

theorem larger : Complete ↔
    (∀ M, accepts M = true → TRIO.seqlex ClimbCut.summit.1 M → roundTrip M = true) ∧
    (∀ a : exbOT.State, ClimbCut.ceiling < readTerm a.1 → ∃ D, Hit a D) := by
  rw [complete_iff]
  refine ⟨fun h => ⟨fun M hm _ => descent_iff.mp (onto_iff.mp h.1) M hm,
    fun a _ => h.2 a⟩,?_⟩
  rintro ⟨h,g⟩
  exact ⟨fun D => (em _).elim (fun hh => roundTrip_iff.mp (h _ (accepts_iff.mpr D.2) hh))
    onto_below,fun a => (lt_or_ge _ _).elim (g a) total_below⟩

#print axioms rank_iff
#print axioms larger
end Ytosk.Inverse.Locate.Climb
