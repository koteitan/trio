import Inverse.GroveRise

/-! # The first extra (111) after the fan -/
namespace Ytosk.Inverse.Grove.High
open T Forest Levels Graft
open Normal (Frame feed omega_psi omega_ot)
open Stack (Tree Roots)
open Principal (standard)
open Mountain (Mass reset)
variable {P M N R A L : Mat} {a b x y g : T} {i j n d r s : Nat} {D E : trio.State}
variable {F : Nat → Nat → Mat}

open Weak.Upper (threshold)
open Peak (top)

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def roof : trio.State := ⟨[(0,0,0),(1,1,1),(2,1,0),(2,0,0),(1,1,1)],
  Locate.accepts_iff.mp (by decide)⟩

def ceiling := Rise.value threshold

theorem family : Rise.Family threshold threshold top :=
  ⟨Fan.mass_one (by decide),by decide,Peak.run threshold⟩

theorem expansion (n : Nat) : expand roof.1 (n+1) = Fan.summit.1 ++ Rise.chain top 1 0 n := by
  have hp : par roof.1 (TRIO.srow roof.1 (roof.1.length-1)) (roof.1.length-1) = some 0 := by decide
  rw [expand_eq_gexp _ _ (by decide) (by decide) hp]
  change TRIO.gexp roof.1 0 4 1 1 (n+1) = _
  have hh (j : Nat) : TRIO.gcopy roof.1 0 4 1 1 j = (j,j,0)::top j (j+1) := by
    have h0 : TRIO.le1 roof.1 0 0 := TRIO.le1_refl (by decide)
    have h1 : TRIO.le1 roof.1 0 1 :=
      ⟨by decide,by decide,.single ((par1_iff _ (by decide : 1 < roof.1.length)).mp (by decide))⟩
    have h2 : TRIO.le1 roof.1 0 2 :=
      ⟨by decide,by decide,.single ((par1_iff _ (by decide : 2 < roof.1.length)).mp (by decide))⟩
    have h3 : ¬ TRIO.le1 roof.1 0 3 := by
      rintro ⟨_,_,h⟩
      cases h with
      | tail _ hh => exact Nat.not_lt_zero _ hh.2.2.2.1
    simp [h0,h1,h2,h3,TRIO.gcopy,List.range'_succ,top,Nat.add_comm,Nat.add_left_comm]
    simp [roof,TRIO.entry,Nat.add_comm]
  simp only [TRIO.gexp,TRIO.gcopies,hh,List.range_succ_eq_map,List.flatMap_cons,
    List.flatMap_map,Rise.chain]
  simp [Nat.add_comm,Nat.add_left_comm];rfl

theorem roots : Roots roof.1 ceiling := by
  have he : evaluate roof.1 = ceiling := by decide
  have ha : Atomic roof.1 := by
    refine ⟨by decide,?_⟩
    intro i hi hl
    change i < 5 at hl
    interval_cases i <;> decide
  rw [← he,Weak.atomic_root ha roof.2.1 roof.2.2]
  exact Forest.atom (consistent roof.2.1 roof.2.2) ha roof.2.1 roof.2.2
    (by rw [← Weak.atomic_root ha roof.2.1 roof.2.2,he];decide)

theorem roof_tree : Tree roof.1 ceiling :=
  Rise.tree family Peak.base roof.2 (by decide) roots expansion


theorem step_tree (n : Nat) :
    Tree (trio.step roof (n+2)).1 (psi z (app threshold (node n threshold)) z) := by
  have hs : standard (expand roof.1 (n+2)) := (trio.step roof (n+2)).2
  change Tree (expand roof.1 _) _
  rw [expansion] at hs ⊢
  exact (resolve (D:=⟨_,hs⟩) Peak.base (family.rep _ n rfl) (family.ot family.root n)).1

open BMRank (rank Correct)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {B C : trio.State}

theorem roof_gt : rank Peak.roof < rank roof := Peel.lex.mpr (Search.lex_iff.mp (by decide))

def segment := roof_tree.cut

theorem includes (h : Peak.segment.Inside B) : segment.Inside B :=
  (Locate.inside_rank _ _).mpr ((BMRank.le h).trans roof_gt.le)

theorem contains_high : segment.Inside Witness.highM := includes Peak.contains_high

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
  "extended Buchholz through the (111) extension of the fan"
  "拡張ブーフホルツの記法で (000)(111)(210)(200)(111) の値以下"
  "standard BM4 matrices through (000)(111)(210)(200)(111)"
  "(000)(111)(210)(200)(111) 以下の標準行列 (BM4)"

def goalsAll := segment.goalsAll contains_high goals.sourceEn goals.sourceJa

theorem rank_val (a : segment.terms.State) :
    Rewrite.rank (bmsAllL_wf 2) (segment.toAll a) = Term.val a.1.1 :=
  segment.rank_val_all a

theorem run_iff_rank (a : exbOT.State) (B : trio.State)
    (h : readTerm a.1 ≤ ceiling ∨ ¬ TRIO.seqlex roof.1 B.1) :
    segment.run? a.1 = some B.1 ↔ Rewrite.rank (bmsAllL_wf 2) (embed B) = Term.val a.1 :=
  segment.run_iff_rank a B (h.imp (domain a).mpr (segment.inside_iff contains_high B).mpr)


theorem step_run (n : Nat) :
    Locate.run (writeTerm (psi z (app threshold (node n threshold)) z))
      (Locate.budget (trio.step roof (n+2)).1.length) =
      some (Fan.summit.1 ++ Rise.chain top 1 0 (n+1)) := by
  have hl := BMRank.decrease (B := roof) (A := trio.step roof (n+2))
    ⟨show roof.1 ≠ [] by decide,n+2,rfl⟩
  have hh := endpoint.down ((Locate.inside_rank segment (trio.step roof (n+2))).mpr hl.le)
  rw [Locate.roundTrip,Bool.and_eq_true,decide_eq_true_eq,← Locate.found_bounded] at hh
  rw [← expansion,← (step_tree n).eval]
  apply Locate.found_bounded.mp
  rw [read_write];exact hh.2

theorem complete_above : Complete ↔
    ∀ B, Earlier B → Weak.Blocks.Pending Peak.rule B → rank roof < rank B → Correct B := by
  rw [Peak.rank_iff]
  refine ⟨fun f B ih h _ => f B ih h,fun f B ih h => ?_⟩
  rcases le_or_gt (rank B) (rank roof) with hl|hl
  · exact BMRank.of_tree (roof_tree.path roof rfl ((Locate.inside_rank segment B).mpr hl))
  exact f B ih h hl

#print axioms complete_above
#print axioms step_run
#print axioms locate_iff_rank
#print axioms run_iff
#print axioms goalsAll
#print axioms rank_val
end Ytosk.Inverse.Grove.High

