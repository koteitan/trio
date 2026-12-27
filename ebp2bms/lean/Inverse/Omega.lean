import Inverse.Snoc

/-! # The first omega steps above the tower limit -/
namespace Ytosk.Inverse.Omega
open T Relation Witness Forest
open Stack (Roots Tree)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)

def b := app Lift.W (Om one)
def height (n : Nat) := psi z (app b (natT n)) z
def summit : Mat := Tower.peak ++ [(1,0,0),(2,0,0)]
def ceiling : T := psi z (app b wT) z

theorem summit_std : Std summit := by
  have h0 := std_take (Std.exp 1 Std.sro) 3 (by decide)
  have h1 := std_take (Std.exp 2 h0) 3 (by decide)
  have h2 := std_take (Std.exp 2 h1) 3 (by decide)
  have h3 := std_take (Std.exp 2 h2) 3 (by decide)
  have h4 := std_take (Std.exp 2 h3) 4 (by decide)
  have h5 := std_take (Std.exp 2 h4) 4 (by decide)
  have h6 := std_take (Std.exp 2 h5) 4 (by decide)
  have h7 := std_take (Std.exp 2 h6) 4 (by decide)
  have h8 := std_take (Std.exp 2 h7) 4 (by decide)
  have h9 := std_take (Std.exp 2 h8) 5 (by decide)
  have h10 := std_take (Std.exp 2 h9) 5 (by decide)
  exact std_take (Std.exp 2 h10) 5 (by decide)

theorem summit_step (k : Nat) : expand summit k = Snoc.line Tower.peak k := by
  change Tower.peak ++ (List.range k).flatMap (fun a => [(1+a*0,0+a*0,0)]) = _
  simp [Snoc.line]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ']; rfl

theorem summit_fs (k : Nat) : fs ceiling (natT k) = height k := by
  have hw : fs wT (natT k) = natT k := by
    have e := fs_succ_arg z z k
    change fs wT _ = mulT one k at e
    rw [e]
    clear e
    induction k with
    | zero => rfl
    | succ k ih => rw [mulT, ih]; rfl
  unfold ceiling height
  rw [fs]
  have ha : app b wT ≠ z := by decide
  have hb : isSucc (app b wT) = false := by decide
  have hc : cof (app b wT) = .omega := by decide
  rw [if_neg ha, if_neg (by rw [hb]; simp), hc]
  simp only
  rw [fs_app _ (by decide), hw]

theorem peak_atomic : Atomic Tower.peak := by
  refine ⟨by decide,?_⟩
  intro i hi h
  change i < 3 at h
  interval_cases i <;> decide

theorem kids (n : Nat) : Tree (expand summit n) (height n) := by
  rw [summit_step]
  exact (Snoc.line_tree peak_atomic Forest.peak (by decide) n).1

theorem summit_atomic : Atomic summit := by
  refine ⟨by decide,?_⟩
  intro i hi h
  change i < 5 at h
  interval_cases i <;> decide

theorem summit_tree : Tree summit ceiling := by
  have he : (valuation summit).o 0 = ceiling := by decide
  have hr : Roots summit ceiling := by
    rw [← he]
    exact atom (consistent summit_std (by decide)) summit_atomic summit_std (by decide)
      (by rw [he]; decide)
  have hc : cof ceiling = .omega := by decide
  refine .node height summit_std (by decide) hr (fun n _ => kids n) ?_ ?_
  · intro n _
    rw [← summit_fs]
    exact (fs_ot_lt hr.ot ⟨isOT_natT n,by rw [hc]; exact ⟨n,rfl⟩⟩).2
  · intro y hy hl
    obtain ⟨n,hn⟩ := fs_cof_omega _ hr.ot hc _ hy hl
    rw [summit_fs] at hn
    exact ⟨n,hn.le⟩

def segment := summit_tree.cut

theorem domain (a : exbOT.State) :
    segment.Below a ↔ readTerm a.1 ≤ ceiling := by
  change readTerm a.1 ≤ evaluate summit ↔ _
  rw [summit_tree.eval]

theorem includes {A : trio.State} (h : Tower.segment.Inside A) : segment.Inside A :=
  h.tail (show trio.Rel Tower.top segment.last from ⟨by change summit ≠ []; decide,0,rfl⟩)

theorem contains_high : segment.Inside highM := includes Tower.contains_high

variable {M : Mat}
theorem extends_tower {a : Term} (h : Tower.run? a = some M) : segment.run? a = some M := by
  rw [Tower.run_spec] at h
  obtain ⟨⟨A,e,ha⟩,hv⟩ := Tower.segment.run_iff.mp h
  exact segment.run_iff.mpr ⟨⟨A,e,includes ha⟩,hv⟩

theorem run_line (n : Nat) :
    segment.run? (writeTerm (height n)) = some (Snoc.line Tower.peak n) := by
  rw [← summit_step]
  refine segment.run_iff.mpr ⟨⟨trio.step segment.last n,rfl,?_⟩,?_⟩
  · exact .single ⟨by change summit ≠ []; decide,n,rfl⟩
  · rw [read_write]; exact Tower.val (kids n)

theorem run_top : segment.run? (writeTerm ceiling) = some summit := by
  refine segment.run_iff.mpr ⟨⟨segment.last,rfl,.refl⟩,?_⟩
  rw [read_write]; exact Tower.val summit_tree

def goals := segment.goals contains_high
  "extended Buchholz through psi_0(Omega_omega + Omega_1 + omega)"
  "拡張ブーフホルツの psi_0(W_w + W_1 + w) 以下"
  "standard BM4 matrices through (000)(111)(110)(100)(200)"
  "(000)(111)(110)(100)(200) 以下の標準行列 (BM4)"

def goalsAll := segment.goalsAll contains_high goals.sourceEn goals.sourceJa

theorem run_iff {a : Term} : segment.run? a = some M ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex summit M ∧ Val M (readTerm a) :=
  segment.run_lex contains_high

open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal

theorem raw_image (M : Mat) : (∃ a, segment.toAll a = asBms M) ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex summit M :=
  segment.raw_image contains_high M

theorem rank_val (a : segment.terms.State) :
    Rewrite.rank (bmsAllL_wf 2) (segment.toAll a) = Term.val a.1.1 :=
  segment.rank_val_all a

theorem rank_of_run {a : Term} (h : segment.run? a = some M) :
    Rewrite.rank (bmsAllL_wf 2) (asBms M) = Term.val a := segment.rank_of_run h

theorem run_iff_rank (a : exbOT.State) (A : trio.State)
    (h : readTerm a.1 ≤ ceiling ∨ ¬ TRIO.seqlex summit A.1) :
    segment.run? a.1 = some A.1 ↔ Rewrite.rank (bmsAllL_wf 2) (embed A) = Term.val a.1 :=
  segment.run_iff_rank a A (h.imp (domain a).mpr (segment.inside_iff contains_high A).mpr)

theorem rank_inverse_iff_above : Complete ↔ segment.Above :=
  segment.rank_inverse_iff_above contains_high

end Ytosk.Inverse.Omega

#print axioms Ytosk.Inverse.Omega.summit_tree
#print axioms Ytosk.Inverse.Omega.goals
#print axioms Ytosk.Inverse.Omega.goalsAll
#print axioms Ytosk.Inverse.Omega.run_line
#print axioms Ytosk.Inverse.Omega.run_top
#print axioms Ytosk.Inverse.Omega.run_iff
#print axioms Ytosk.Inverse.Omega.rank_val
#print axioms Ytosk.Inverse.Omega.rank_of_run
#print axioms Ytosk.Inverse.Omega.rank_inverse_iff_above
