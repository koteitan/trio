import Inverse.WeakFaceOrigin

/-! # A common upper bound for all the strips and a reduction for the full inverse -/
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

namespace Stairs
open Copies (Prefix)
variable {R N S : Mat} {m k : Nat}
open Copies (Block)
open Low (part)
open Upper (threshold)
open Levels (Seat node)
variable {ρ : Valn}



open Upper (Bound)

open Sibling (Copy copy row)
open Blocks (Edge Face)
open Quad (block limit)
open Quad.End (band)
variable {c : Nat × Nat × Nat}

open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Blocks (Rule Pending)

theorem rule (k n : Nat) : Rule (strip k n) threshold := (extend k n).exact.rule

theorem edge (k n : Nat) : Edge (strip k n) Fan.summit :=
  ⟨fan_regular.toLarge,Blocks.clean_fan (rule k n).block,le_rfl⟩

def point (k n : Nat) := Blocks.cap (rule k n) (edge k n)

theorem point_tree (k n : Nat) : Tree (point k n).1 (Low.val threshold (height k n)) :=
  ((extend k n).exact.append (edge k n) fan_base).tree

def PendingAll (A : trio.State) := ∀ k n, Pending (rule k n) A

theorem all (H : ∀ A, Earlier A → PendingAll A → Certified A.1) :
    ∀ A : trio.State, Certified A.1 := by
  apply all_of_critical
  intro A ih hc
  have hu : rank Fan.summit < rank A := Peel.lex.mpr hc.2
  by_cases hh : PendingAll A
  · exact H A ih hh
  unfold PendingAll at hh
  push Not at hh
  obtain ⟨k,n,hn⟩ := hh
  let f := rule k n
  by_cases hs : Blocks.Clean (strip k n) A.1
  · have h : Edge (strip k n) A := ⟨hc.1.toLarge,hs,hu.le⟩
    by_cases he : ∃ B : trio.State, ∃ g : Edge (strip k n) B, A = (Blocks.cap f g)
    · obtain ⟨B,g,rfl⟩ := he
      exact Blocks.certify_cap f g (ih B (BMRank.rank_lt_iff.mp (Blocks.lt f g)))
    exact (hn ((Blocks.pending_iff f).mpr ⟨h,hu,he⟩)).elim
  obtain ⟨B,g,hb,hl⟩ := Blocks.cover f hc.1.toLarge hu.le hs
  have ht := Blocks.certify_cap f g (ih B (BMRank.rank_lt_iff.mp hb))
  exact ht.path (Blocks.cap f g) rfl (BMRank.rank_lt_iff.mp hl).to_reflTransGen

theorem rank_iff : Complete ↔ ∀ A, Earlier A → PendingAll A → Correct A := by
  refine ⟨fun h A _ _ => BMRank.complete_iff.mp h A,fun h => ?_⟩
  apply Forest.complete
  apply all
  intro A ih hc
  obtain ⟨ho,he⟩ := h A ih hc
  have ha := (hc 0 0).1.large.atomic
  apply BMRank.certified_of_rank ih ha
  · rw [← atomic_root ha A.2.1 A.2.2];exact ho
  rw [← BMRank.principal,← atomic_root ha A.2.1 A.2.2];exact he

theorem bounds_iff : Complete ↔ ∀ A, Earlier A → PendingAll A → Remaining.At A.1 := by
  refine ⟨fun h A ih hc => Weak.bounds_iff.mp h A ih (hc 0 0).critical,fun h => ?_⟩
  apply Forest.complete
  apply all
  intro A ih hc
  have hb := h A ih hc
  have ha := (hc 0 0).1.large.atomic
  apply certify ih ha _ hb
  rw [← atomic_root ha A.2.1 A.2.2]
  exact hb.1

theorem above_point (h : PendingAll A) (k n : Nat) : rank (point k n) < rank A :=
  (h k n).2.2 _ (edge k n) (h k n).2.1

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def roof : trio.State :=
  ⟨limit Fan.summit.1 ++ [(2,1,0),(3,0,0)],Locate.accepts_iff.mp (by decide)⟩
def term := Low.val threshold (app threshold (Low.part one))

theorem steps (n : Nat) : trio.step roof n = point n 0 := by
  apply Subtype.ext
  change expand (limit Fan.summit.1 ++ [(2,1,0),(3,0,0)]) n = Fan.summit.1 ++ strip n 0
  rw [tail_step,strip,List.replicate_zero,List.append_nil,line,← List.append_assoc];rfl

theorem fs_eq (n : Nat) : fs term (natT n) = Low.val threshold (height n 0) := by
  have hm := Low.limit_fs threshold (by decide : app threshold (Low.part one) ≠ z) (by decide) n
  rw [term,hm.2,fs_app _ (by decide : Low.part one ≠ z),height,show natT 0 = z by rfl,app_z_right]
  rw [show Low.part one = psi one (app z one) z by rfl,fs_succ_arg]
  rfl


theorem roof_tree : Tree roof.1 term := by
  have he : evaluate roof.1 = term := by decide
  have ha : Atomic roof.1 := by
    have hb : Block (block ++ [(2,1,0),(3,0,0)]) := by
      refine ⟨by decide,rfl,fun j hj hl => ?_⟩
      change j < 6 at hl
      interval_cases j <;> decide
    change Atomic (Fan.summit.1 ++ block ++ [(2,1,0),(3,0,0)])
    rw [List.append_assoc];exact (Blocks.large fan_regular.toLarge hb).atomic
  have hr : Roots roof.1 term := by
    rw [← he,atomic_root ha roof.2.1 roof.2.2]
    exact Forest.atom (consistent roof.2.1 roof.2.2) ha roof.2.1 roof.2.2
      (by rw [← atomic_root ha roof.2.1 roof.2.2,he];decide)
  have hc : cof term = .omega := by decide
  refine .node (fun n => fs term (natT n)) roof.2.1 roof.2.2 hr ?_ ?_ ?_
  · intro n _
    change Tree (trio.step roof n).1 (fs term (natT n))
    rw [steps,fs_eq];exact point_tree n 0
  · exact fun n _ => (Normal.omega_ot hr.ot hc n).2
  intro y hy hu
  obtain ⟨n,he⟩ := fs_cof_omega _ hr.ot hc _ hy hu
  exact ⟨n,he.le⟩

theorem below (k n : Nat) : rank (point k n) < rank roof := by
  have hh : rank (point (k+1) 0) < rank roof := by
    rw [← steps]
    exact BMRank.rank_lt_iff.mpr (.single ⟨show roof.1 ≠ [] by decide,k+1,rfl⟩)
  apply lt_of_lt_of_le _ hh.le
  rw [Peel.lex]
  change TRIO.seqlex (Fan.summit.1 ++ strip k n) (Fan.summit.1 ++ strip (k+1) 0)
  rw [TRIO.seqlex_append_cancel,strip,strip,succ,List.replicate_zero,List.append_nil,
    TRIO.seqlex_append_cancel]
  cases n with
  | zero => simp
  | succ n => rw [List.replicate_succ];exact .inl (by simp [TRIO.collt])

theorem roof_gt : rank Repeat.roof < rank roof := Peel.lex.mpr (Search.lex_iff.mp (by decide))

def segment := roof_tree.cut
theorem includes (h : Repeat.segment.Inside A) : segment.Inside A :=
  (Locate.inside_rank _ _).mpr ((BMRank.le h).trans roof_gt.le)

theorem contains_high : segment.Inside Witness.highM := includes Repeat.contains_high

theorem domain (a : exbOT.State) : segment.Below a ↔ readTerm a.1 ≤ term := by
  change readTerm a.1 ≤ evaluate roof.1 ↔ _
  rw [roof_tree.eval]

theorem run_iff {a : Term} : segment.run? a = some M ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex roof.1 M ∧ Val M (readTerm a) :=
  segment.run_lex contains_high

theorem endpoint : Locate.Endpoint segment := by
  change Locate.roundTrip roof.1 = true
  decide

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
  "extended Buchholz through the (110)(221)(320)(300)(210)(300) extension of the fan"
  "拡張ブーフホルツの記法で (000)(111)(210)(200)(110)(221)(320)(300)(210)(300) の値以下"
  "standard BM4 matrices through (000)(111)(210)(200)(110)(221)(320)(300)(210)(300)"
  "(000)(111)(210)(200)(110)(221)(320)(300)(210)(300) 以下の標準行列 (BM4)"

def goalsAll := segment.goalsAll contains_high goals.sourceEn goals.sourceJa

theorem rank_val (a : segment.terms.State) :
    Rewrite.rank (bmsAllL_wf 2) (segment.toAll a) = Term.val a.1.1 :=
  segment.rank_val_all a

theorem run_iff_rank (a : exbOT.State) (A : trio.State)
    (h : readTerm a.1 ≤ term ∨ ¬ TRIO.seqlex roof.1 A.1) :
    segment.run? a.1 = some A.1 ↔ Rewrite.rank (bmsAllL_wf 2) (embed A) = Term.val a.1 :=
  segment.run_iff_rank a A (h.imp (domain a).mpr (segment.inside_iff contains_high A).mpr)



theorem roof_le (h : PendingAll A) : rank roof ≤ rank A := by
  rw [BMRank.eqn roof (by decide)]
  refine Ordinal.iSup_le (fun n => Order.succ_le_of_lt ?_)
  rw [steps];exact above_point h _ _

theorem complete_above : Complete ↔
    ∀ A, Earlier A → PendingAll A → rank roof < rank A → Correct A := by
  rw [rank_iff]
  refine ⟨fun f A ih h _ => f A ih h,fun f A ih h => ?_⟩
  rcases (roof_le h).eq_or_lt with he|he
  · rw [← Common.injective he]
    apply BMRank.of_tree
    unfold Certified;rw [roof_tree.eval];exact roof_tree
  exact f A ih h he

theorem point_run (k n : Nat) :
    Locate.run (writeTerm (Low.val threshold (height k n)))
      (Locate.budget (point k n).1.length) = some (point k n).1 := by
  have hh := endpoint.down ((Locate.inside_rank segment (point k n)).mpr (below k n).le)
  rw [Locate.roundTrip,Bool.and_eq_true,decide_eq_true_eq,← Locate.found_bounded] at hh
  rw [← (point_tree k n).eval]
  apply Locate.found_bounded.mp
  rw [read_write];exact hh.2

#print axioms complete_above
#print axioms bounds_iff
#print axioms point_tree
#print axioms roof_tree
#print axioms point_run
#print axioms locate_iff_rank
#print axioms run_iff
#print axioms goalsAll
#print axioms rank_val
end Stairs
end Ytosk.Inverse.Weak

