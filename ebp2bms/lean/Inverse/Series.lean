import Inverse.Graft

/-! # All finite multiples of Omega_1 after Omega_omega, and their limit -/
namespace Ytosk.Inverse.Series
open T Relation Witness Forest Graft
open Stack (Tree Roots)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)

def line (k : Nat) := highM.1 ++ List.replicate k (1,1,0)
def arg (k : Nat) := app Lift.W (mulT (Om one) k)
def height (k : Nat) := psi z (arg k) z

def summit : Mat := Tower.peak ++ [(2,0,0)]
def lastArg := app Lift.W (psi one one z)
def ceiling : T := psi z lastArg z

theorem summit_std : Std summit := by
  have h0 := std_take (Std.exp 1 Std.sro) 3 (by decide)
  have h1 := std_take (Std.exp 2 h0) 3 (by decide)
  have h2 := std_take (Std.exp 2 h1) 3 (by decide)
  have h3 := std_take (Std.exp 2 h2) 3 (by decide)
  have h4 := std_take (Std.exp 2 h3) 4 (by decide)
  have h5 := std_take (Std.exp 2 h4) 4 (by decide)
  have h6 := std_take (Std.exp 2 h5) 4 (by decide)
  exact std_take (Std.exp 2 h6) 4 (by decide)

theorem summit_step (k : Nat) : expand summit k = line k := by
  change highM.1 ++ (List.range k).flatMap (fun a => [(1+a*0,1+a*0,0)]) = _
  simp [line]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,ih,List.replicate_succ']; rfl

theorem line_std (k : Nat) : Std (line k) ∧ line k ≠ SRO := by
  rw [← summit_step]
  exact ⟨.exp _ summit_std,expand_ne_SRO summit_std k⟩

theorem line_succ (k : Nat) : line (k+1) = diag (line k) := by
  unfold line diag
  rw [List.replicate_succ',List.append_assoc]

theorem arg_succ (k : Nat) : arg (k+1) = endArg (arg k) := by
  unfold arg endArg
  rw [app_assoc]
  congr 1
  induction k with
  | zero => rfl
  | succ k ih =>
    change app (Om one) (mulT (Om one) (k+1)) =
      app (app (Om one) (mulT (Om one) k)) (Om one)
    rw [app_assoc,ih]

theorem seed (k : Nat) : Graft.Seed (line k) (arg k) := by
  induction k with
  | zero =>
    refine ⟨?_,?_,by decide,?_⟩
    · refine ⟨by decide,?_⟩
      intro i hi hh
      change i < 2 at hh; interval_cases i; decide
    · exact Stack.line_tree 0
    · intro q hq
      change q ∈ [Lift.W] at hq
      rw [List.mem_singleton.mp hq]; decide
  | succ k ih =>
    have h := line_std (k+1)
    rw [line_succ] at h
    rw [line_succ,arg_succ]
    exact advance ih h.1 h.2

theorem summit_fs (n : Nat) : fs ceiling (natT n) = height n := by
  have h : fs (psi one one z) (natT n) = mulT (Om one) n := fs_succ_arg one z n
  unfold ceiling lastArg height arg
  rw [fs]
  have hl : app Lift.W (psi one one z) ≠ z := by decide
  have h1 : isSucc (app Lift.W (psi one one z)) = false := by decide
  have h2 : cof (app Lift.W (psi one one z)) = .omega := by decide
  rw [if_neg hl,if_neg (by rw [h1]; decide),h2]
  simp only
  rw [fs_app _ (by decide),h]

theorem kids (n : Nat) : Tree (expand summit n) (height n) := by
  rw [summit_step]
  exact (seed n).tree

theorem summit_atomic : Atomic summit := by
  refine ⟨by decide,?_⟩
  intro i hi h
  change i < 4 at h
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


theorem includes {A : trio.State} (h : Omega.segment.Inside A) : segment.Inside A := by
  have he : TRIO.seqlex Omega.summit summit := by
    simp [Omega.summit,Tower.peak,summit,TRIO.seqlex,TRIO.collt]
  have hr := Interval.reach_lex segment.last Omega.segment.last (by change Omega.summit ≠ []; decide) he
  exact h.trans hr.to_reflTransGen

theorem contains_high : segment.Inside highM := includes Omega.contains_high

variable {M : Mat}
theorem extends_omega {a : Term} (h : Omega.segment.run? a = some M) : segment.run? a = some M := by
  obtain ⟨⟨A,e,ha⟩,hv⟩ := Omega.segment.run_iff.mp h
  exact segment.run_iff.mpr ⟨⟨A,e,includes ha⟩,hv⟩

theorem run_line (n : Nat) : segment.run? (writeTerm (height n)) = some (line n) := by
  rw [← summit_step]
  refine segment.run_iff.mpr ⟨⟨trio.step segment.last n,rfl,?_⟩,?_⟩
  · exact .single ⟨by change summit ≠ []; decide,n,rfl⟩
  · rw [read_write]; exact Tower.val (kids n)

theorem run_diagonal (k n : Nat) :
    segment.run? (writeTerm (tower (arg k) n)) = some (expand (line (k+1)) n) := by
  have h := line_std (k+1)
  rw [line_succ] at h
  have ht := diag_kids (seed k) h.1 h.2 n
  rw [← line_succ] at ht
  obtain ⟨⟨A,he,ha⟩,_⟩ := segment.run_iff.mp (run_line (k+1))
  rw [← he] at ht ⊢
  refine segment.run_iff.mpr ⟨⟨trio.step A n,rfl,segment.down ha ⟨?_,n,rfl⟩⟩,?_⟩
  · change A.1 ≠ []
    rw [he]; exact (seed _).atomic.1
  · rw [read_write]; exact Tower.val ht

theorem run_top : segment.run? (writeTerm ceiling) = some summit := by
  refine segment.run_iff.mpr ⟨⟨segment.last,rfl,.refl⟩,?_⟩
  rw [read_write]; exact Tower.val summit_tree

def goals := segment.goals contains_high
  "extended Buchholz through psi_0(Omega_omega + Omega_1 * omega)"
  "拡張ブーフホルツの psi_0(W_w + W_1 * w) 以下"
  "standard BM4 matrices through (000)(111)(110)(200)"
  "(000)(111)(110)(200) 以下の標準行列 (BM4)"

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


theorem summit_seed : Graft.Seed summit lastArg := by
  refine ⟨summit_atomic,summit_tree,by decide,?_⟩
  intro q hq
  change q ∈ [Lift.W,psi one one z] at hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl <;> decide

theorem exponent (k : Nat) :
    BMRank.idx ⟨⟨line k,line_std k⟩,(seed k).atomic⟩ =
      Ordinal.log Ordinal.omega0 (Ord.psi (BMRank.value (arg k)) 0) := by
  let A : BMRank.Single := ⟨⟨line k,line_std k⟩,(seed k).atomic⟩
  have ht : Certified (line k) := by unfold Certified; rw [(seed k).tree.eval]; exact (seed k).tree
  have h := ((BMRank.index_iff A).mp (BMRank.of_tree ht)).2
  change BMRank.idx A = Ordinal.log Ordinal.omega0 (BMRank.value (evaluate (line k))) at h
  rw [(seed k).tree.eval] at h
  simpa only [BMRank.value,writeTerm,Term.val_cons,Term.val_nil,add_zero] using h



end Ytosk.Inverse.Series

#print axioms Ytosk.Inverse.Series.summit_tree
#print axioms Ytosk.Inverse.Series.summit_seed
#print axioms Ytosk.Inverse.Series.goals
#print axioms Ytosk.Inverse.Series.goalsAll
#print axioms Ytosk.Inverse.Series.run_line
#print axioms Ytosk.Inverse.Series.run_diagonal
#print axioms Ytosk.Inverse.Series.run_top
#print axioms Ytosk.Inverse.Series.rank_val
#print axioms Ytosk.Inverse.Series.rank_inverse_iff_above
#print axioms Ytosk.Inverse.Series.exponent
