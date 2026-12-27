import Inverse.WeakWords
import Inverse.LocateExamples

namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

open Low (limit lastArg ceiling part)
open BMRank (rank Correct)
variable {A B D : trio.State}

namespace Cap
open Copies (Prefix)
variable {R N : Mat}

open Googology Googology.Notation.ExBuchholz Ordinal
open Epsilon (Points number number_rank)
open Low (put series)
open scoped Ordinal
variable {X Y : Points} {α β : Ordinal.{0}}

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

abbrev Site := {A : trio.State // Boundary A}

def move (a : Site) : Site := ⟨a.2.cap,a.2.next⟩

def chain (a : Site) (n : Nat) := (move^[n] a).1

theorem chain_next (a : Site) (n : Nat) :
    chain a (n+1) = (move^[n] a).2.cap := by
  rw [chain,Function.iterate_succ_apply'];rfl

theorem chain_lt (a : Site) : StrictMono (fun n => rank (chain a n)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [chain_next]
  exact (move^[n] a).2.lt

theorem chain_fixed (a : Site) (n : Nat) : Zeta (rank (chain a (n+1))) := by
  rw [chain_next];exact (move^[n] a).2.fixed

theorem chain_tree (a : Site) (s : Base a.1.1 b) (n : Nat) :
    Base (chain a n).1 (lastArg^[n] b) := by
  induction n with
  | zero => exact s
  | succ n ih =>
    rw [chain_next,Function.iterate_succ_apply']
    have ht : Certified (chain a n).1 := by unfold Certified;rw [ih.tree.eval];exact ih.tree
    exact (Insert.limit_seed ih ((move^[n] a).2.strong ht) (move^[n] a).2.standard).1

def start := app (Snoc.arg Fan.summit.1) (part Badge.apex)

theorem top_base : Base top.1 start :=
  ⟨top_boundary.large.atomic,by
    have he : Badge.ceiling (Snoc.arg Fan.summit.1) = psi z start z := by decide
    rw [← he]
    exact top_tree,
    Fixed.high (Tower.inv top_tree) top_boundary.large.free (consistent top.2.1 top.2.2)⟩

theorem top_large : Low.Large top.1 (Om two) := by
  intro q hq
  have he : Snoc.arg top.1 = start := by decide
  rw [he] at hq
  exact (show ∀ q ∈ summands start, part (Om two) ≤ q by decide) q hq

def roof : trio.State := ⟨Woods.limit top.1,Locate.accepts_iff.mp (by decide)⟩
def term := Woods.ceiling start
theorem roof_tree : Tree roof.1 term :=
  Wood.limit_tree top_base (by decide) top_large roof.2

def line (n : Nat) := chain ⟨top,top_boundary⟩ n
theorem line_tree (n : Nat) : Tree (line n).1 (psi z (lastArg^[n] start) z) :=
  (chain_tree ⟨top,top_boundary⟩ top_base n).tree

theorem line_below (n : Nat) : rank (line n) < rank roof := by
  apply Peel.lex.mpr
  change TRIO.seqlex _ (Woods.limit top.1)
  cases n with
  | zero => rw [Woods.limit,diag,List.append_assoc];exact TRIO.seqlex_prefix (by decide) _
  | succ n =>
    have hm : ∃ R, (line (n+1)).1 = limit top.1 ++ R := by
      induction n with
      | zero => exact ⟨[],(List.append_nil _).symm⟩
      | succ n ih =>
        obtain ⟨R,hr⟩ := ih
        refine ⟨R ++ [(1,1,0),(2,1,0)],?_⟩
        rw [line,chain_next]
        change limit (line (n+1)).1 = _
        simp [Low.limit,diag,hr]
    obtain ⟨R,hr⟩ := hm
    rw [hr,Low.limit,Woods.limit,List.append_assoc,TRIO.seqlex_append_cancel]
    exact .inl (by simp [TRIO.collt])

open Term (exbOT exbOT_wf)
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal

def segment := roof_tree.cut
def stage (n : Nat) := (line_tree n).cut

theorem includes (h : Fan.segment.Inside A) : segment.Inside A :=
  (Locate.inside_rank _ _).mpr ((BMRank.le h).trans (top_gt.trans (line_below 0)).le)

theorem contains_high : segment.Inside Witness.highM := includes Fan.contains_high

theorem domain (a : exbOT.State) : segment.Below a ↔ readTerm a.1 ≤ term := by
  change readTerm a.1 ≤ evaluate roof.1 ↔ _
  rw [roof_tree.eval]

theorem run_iff {a : Term} : segment.run? a = some M ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex roof.1 M ∧ Val M (readTerm a) :=
  segment.run_lex contains_high

theorem endpoint : Locate.Endpoint segment := by
  change Locate.roundTrip roof.1 = true
  decide

theorem stages (n : Nat) : Locate.Endpoint (stage n) :=
  endpoint.down ((Locate.inside_rank _ (line n)).mpr (line_below n).le)

theorem extends_line (n : Nat) {a : Term} (h : (stage n).run? a = some M) :
    segment.run? a = some M := by
  obtain ⟨⟨A,e,ha⟩,hv⟩ := (stage n).run_iff.mp h
  exact segment.run_iff.mpr ⟨⟨A,e,(Locate.inside_rank _ _).mpr
    ((BMRank.le ha).trans (line_below n).le)⟩,hv⟩

theorem locate_iff_rank (a : exbOT.State) (D : trio.State)
    (h : readTerm a.1 ≤ term ∨ ¬ TRIO.seqlex roof.1 D.1) :
    Locate.run a.1 (Locate.budget D.1.length) = some D.1 ↔
    Rewrite.rank (bmsAllL_wf 2) (embed D) = Term.val a.1 :=
  Locate.run_iff.symm.trans (endpoint.iff_rank
    (h.imp (domain a).mpr (segment.inside_iff contains_high D).mpr))

theorem run_top : segment.run? (writeTerm term) = some roof.1 := by
  refine segment.run_iff.mpr ⟨⟨segment.last,rfl,.refl⟩,?_⟩
  rw [read_write];exact Tower.val roof_tree

def goals := segment.goals contains_high
  "extended Buchholz through the (110)(220) extension of the marked fan"
  "拡張ブーフホルツの記法で (000)(111)(210)(200)(110)(221)(220)(110)(220) の値以下"
  "standard BM4 matrices through (000)(111)(210)(200)(110)(221)(220)(110)(220)"
  "(000)(111)(210)(200)(110)(221)(220)(110)(220) 以下の標準行列 (BM4)"

def goalsAll := segment.goalsAll contains_high goals.sourceEn goals.sourceJa

#print axioms chain_tree
#print axioms roof_tree
#print axioms stages
#print axioms locate_iff_rank
#print axioms run_iff
#print axioms goalsAll
end Cap
end Ytosk.Inverse.Weak

