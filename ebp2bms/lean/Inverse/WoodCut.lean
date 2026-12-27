import Inverse.WoodLimit

/-! # A complete inverse and SRO search through psi_0(Omega_omega + psi_1(Omega_2)) -/
namespace Ytosk.Inverse.Woods
open T Relation Forest Graft Witness
open Stack (Tree Roots)
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {M : Mat} {A : trio.State} {a : exbOT.State}

theorem standard_limit {P : Mat} (h : Gaps.Gate P) (hl : 1 < P.length)
    (hf : col P 1 = (1,1,1)) : standard (limit P) := by
    have hs := Sibling.lift_two h.base.seed.atomic hl hf h.ext
    have hp : par (diag P ++ [(2,2,1)]) 2 (diag P).length = some P.length := by
      have hc : col (diag P ++ [(2,2,1)]) (diag P).length = (2,2,1) :=
        Blocks.col_right _ [(2,2,1)] 0
      rw [par,Sibling.last_parent_one _ _ (by decide) (by decide),climb,
        if_pos (by rw [e2_of_col hc,e2_of_col (Sibling.last_diag _ _)]; decide)]
    have h1 : Sibling.Copy (diag P ++ [(2,2,1)]) (diag P) P.length 1 1 :=
      Sibling.copy (Sibling.row _ _) hp (by decide)
        (by rw [e0_of_col (Sibling.last_diag _ _)]; rfl) (by rw [e1_of_col (Sibling.last_diag _ _)]; rfl)
    exact (h1.first hs (Sibling.last_diag _ _)).2


def summit := limit highM.1

theorem summit_std : standard summit := by
  have h0 := std_take (Std.exp 1 Std.sro) 3 (by decide)
  have h1 := std_take (Std.exp 2 h0) 3 (by decide)
  have h2 := std_take (Std.exp 2 h1) 3 (by decide)
  have h3 := std_take (Std.exp 2 h2) 3 (by decide)
  have h4 := std_take (Std.exp 2 h3) 4 (by decide)
  exact ⟨std_take (Std.exp 2 h4) 4 (by decide),by decide⟩

theorem high_large : Low.Large highM.1 (Om two) := by
  intro q hq
  change q ∈ [Lift.W] at hq
  rw [List.mem_singleton.mp hq]; decide

theorem summit_tree : Tree summit (ceiling Lift.W) :=
  limit_tree (Series.seed 0) (by decide) (by decide) high_large summit_std


def segment := summit_tree.cut

theorem domain (a : exbOT.State) :
    segment.Below a ↔ readTerm a.1 ≤ ceiling Lift.W := by
  change readTerm a.1 ≤ evaluate summit ↔ _
  rw [summit_tree.eval]

theorem includes {A : trio.State} (h : Low.segment.Inside A) : segment.Inside A := by
  have he : TRIO.seqlex Low.summit summit := by
    change TRIO.seqlex [(0,0,0),(1,1,1),(1,1,0),(2,1,0)] [(0,0,0),(1,1,1),(1,1,0),(2,2,0)]
    simp [TRIO.seqlex,TRIO.collt]
  exact h.trans (BMRank.rank_lt_iff.mp (Peel.lex.mpr he)).to_reflTransGen

theorem contains_high : segment.Inside highM := includes Low.contains_high

theorem extends_low {a : Term} (h : Low.segment.run? a = some M) :
    segment.run? a = some M := by
  obtain ⟨⟨A,e,ha⟩,hv⟩ := Low.segment.run_iff.mp h
  exact segment.run_iff.mpr ⟨⟨A,e,includes ha⟩,hv⟩

theorem run_top : segment.run? (writeTerm (ceiling Lift.W)) = some summit := by
  refine segment.run_iff.mpr ⟨⟨segment.last,rfl,.refl⟩,?_⟩
  rw [read_write]; exact Tower.val summit_tree

def goals := segment.goals contains_high
  "extended Buchholz through psi_0(Omega_omega + psi_1(Omega_2))"
  "拡張ブーフホルツの psi_0(W_w + psi_1(W_2)) 以下"
  "standard BM4 matrices through (000)(111)(110)(220)"
  "(000)(111)(110)(220) 以下の標準行列 (BM4)"

def goalsAll := segment.goalsAll contains_high goals.sourceEn goals.sourceJa

theorem run_iff {a : Term} : segment.run? a = some M ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex summit M ∧ Val M (readTerm a) :=
  segment.run_lex contains_high

open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal

theorem rank_val (a : segment.terms.State) :
    Rewrite.rank (bmsAllL_wf 2) (segment.toAll a) = Term.val a.1.1 :=
  segment.rank_val_all a

theorem run_iff_rank (a : exbOT.State) (A : trio.State)
    (h : readTerm a.1 ≤ ceiling Lift.W ∨ ¬ TRIO.seqlex summit A.1) :
    segment.run? a.1 = some A.1 ↔ Rewrite.rank (bmsAllL_wf 2) (embed A) = Term.val a.1 :=
  segment.run_iff_rank a A (h.imp (domain a).mpr (segment.inside_iff contains_high A).mpr)

def path := [1,1,2,1,2,1,2,2,2]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem checked : Search.route summit (ceiling Lift.W) SRO path = true := by decide

theorem succeeds (x : segment.terms.State) :
    ∃ k, search x.1 k = some (segment.convert x).1.1 := by
  have hc : Search.route segment.last.1 (evaluate segment.last.1) SRO path = true := by
    change Search.route summit (evaluate summit) _ _ = true
    rw [summit_tree.eval]; exact checked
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
  apply Low.exact_iff.mpr
  intro a _
  rcases le_or_gt (readTerm a.1) (ceiling Lift.W) with hl|hl
  · exact exact_below hl
  exact h a hl


theorem run_height (n : Nat) :
    segment.run? (writeTerm (psi z (app Lift.W (height n)) z)) = some (highM.1 ++ branch 1 n) := by
  have he := limit_expand highM.1 n
  have hs : standard (highM.1 ++ branch 1 n) := by
    rw [← he]; exact ⟨.exp _ summit_std.1,expand_ne_SRO summit_std.1 _⟩
  have ho : isOT (psi z (app Lift.W (height n)) z) = true := by
    cases n with
    | zero => rw [show height 0 = z from rfl,app_z_right]; decide
    | succ n =>
      rw [← limit_fs_eq]
      exact (fs_ot_lt summit_tree.data.2.2.ot ⟨isOT_natT n,by rw [limit_cof]; exact ⟨n,rfl⟩⟩).1
  refine segment.run_iff.mpr ⟨⟨trio.step segment.last n,he,
    .single ⟨(limit_atomic (Series.seed 0).atomic).1,n,rfl⟩⟩,?_⟩
  rw [read_write]
  exact Tower.val (resolve (D := ⟨_,hs⟩) (Series.seed 0) (by decide) ⟨_,_,branch_word _ _,rfl,rfl⟩ ho)

theorem rank_inverse_iff_above : Complete ↔ segment.Above :=
  segment.rank_inverse_iff_above contains_high

#print axioms rank_val
#print axioms search_iff
#print axioms exact_iff
#print axioms run_height
#print axioms rank_inverse_iff_above
end Ytosk.Inverse.Woods
