import Inverse.VaultReturnLayerDescent

/-!
# Total conversion between countable extended Buchholz terms and standard TSS

Both functions compute. The proof that some budget suffices is used only for
termination. The reverse direction uses the original evaluation on the matrix.
-/

namespace Ytosk.Inverse.Correspondence
open Googology Googology.Notation.ExBuchholz Relation
open Term (exbOT exbOT_wf)

theorem complete : Forest.Complete :=
  Extension.Walk.Ranked.Cut.full_correspondence

theorem descent : Desc3 := (rank_inverse_iff.mp complete).1
theorem evalCof : EvalCof := (rank_inverse_iff.mp complete).2

private theorem succeeds (a : exbOT.State) (k : Nat) :
    ∃ d, (search a (k+d)).isSome = true := by
  obtain ⟨j,hj⟩ := search_eventually descent evalCof a
  exact ⟨j,by rw [hj _ (by omega)];rfl⟩

private theorem closer (a : exbOT.State) (k : Nat) (miss : search a k = none) :
    Nat.find (succeeds a (k+1)) < Nat.find (succeeds a k) := by
  have ok := Nat.find_spec (succeeds a k)
  cases e : Nat.find (succeeds a k) with
  | zero => rw [e,Nat.add_zero,miss] at ok;contradiction
  | succ d =>
    rw [e,show k+d.succ=k+1+d by omega] at ok
    exact Nat.lt_succ_of_le (Nat.find_min' (succeeds a (k+1)) ok)

/-- Increase the bound on both depth and copy count until search succeeds. -/
private def run (a : exbOT.State) (k : Nat) : {M : Mat // ∃ j, search a j = some M} :=
  match eq : search a k with
  | some M => ⟨M,k,eq⟩
  | none => run a (k+1)
termination_by Nat.find (succeeds a k)
decreasing_by exact closer a k eq

private theorem run_eq (a : exbOT.State) : (run a 1).1 = (inverse evalCof a).1 := by
  obtain ⟨_,h⟩ := (run a 1).2
  exact (search_eq_inverse descent evalCof h).symm

/-- Convert a countable standard term to its unique standard matrix below SRO. -/
def toTrio (a : exbOT.State) : trio.State :=
  ⟨(run a 1).1,by rw [run_eq];exact (inverse evalCof a).2⟩

theorem toTrio_eq : toTrio = inverse evalCof :=
  funext fun a => Subtype.ext (run_eq a)

theorem graph : IsInverse toTrio := by
  rw [toTrio_eq]
  exact inverse_spec descent evalCof

theorem bijective : Function.Bijective toTrio := ⟨graph.injective,graph.onto descent⟩

theorem evaluate_toTrio (a : exbOT.State) : evaluate (toTrio a).1 = readTerm a.1 :=
  val_unique (evaluate_val (toTrio a).2.1 (toTrio a).2.2) ((graph a _).mp rfl)

/-- Read the original Ytosk value as a countable standard term. -/
def toPsi (M : trio.State) : exbOT.State :=
  ⟨writeTerm (evaluate M.1),by
    obtain ⟨a,rfl⟩ := bijective.2 M
    rw [evaluate_toTrio,write_read]
    exact a.2⟩

@[simp] theorem toPsi_toTrio (a : exbOT.State) : toPsi (toTrio a) = a := by
  apply Subtype.ext
  change writeTerm (evaluate (toTrio a).1) = a.1
  rw [evaluate_toTrio,write_read]

@[simp] theorem toTrio_toPsi (M : trio.State) : toTrio (toPsi M) = M := by
  obtain ⟨a,rfl⟩ := bijective.2 M
  rw [toPsi_toTrio]

def equivalence : exbOT.State ≃ trio.State :=
  ⟨toTrio,toPsi,toPsi_toTrio,toTrio_toPsi⟩

theorem reach (a b : exbOT.State) :
    TransGen trio.Rel (toTrio b) (toTrio a) ↔ TransGen exbOT.Rel b a :=
  graph.reach descent a b

theorem order (a b : exbOT.State) :
    TRIO.seqlex (toTrio a).1 (toTrio b).1 ↔ a.1 < b.1 := by
  have ha := (graph a _).mp rfl
  have hb := (graph b _).mp rfl
  rw [← read_lt]
  refine ⟨value_strict descent hb ha,fun lt => ?_⟩
  rcases TRIO.seqlex_total (toTrio a).1 (toTrio b).1 with eq | l | g
  · rw [eq] at ha
    exact (lt.ne (val_unique ha hb)).elim
  · exact l
  exact (lt.not_gt (value_strict descent ha hb g)).elim

theorem reverse_reach (M N : trio.State) :
    TransGen exbOT.Rel (toPsi N) (toPsi M) ↔ TransGen trio.Rel N M := by
  rw [← reach,toTrio_toPsi,toTrio_toPsi]

theorem cofinal (a : exbOT.State) (M : trio.State) (h : trio.Rel M (toTrio a)) :
    ∃ b, exbOT.Rel b a ∧ ReflTransGen trio.Rel M (toTrio b) :=
  graph.cofinal descent a M h

theorem reverse_cofinal (M : trio.State) (a : exbOT.State) (h : exbOT.Rel a (toPsi M)) :
    ∃ N, trio.Rel N M ∧ ReflTransGen exbOT.Rel a (toPsi N) := by
  have path := (reach _ _).mpr (.single h)
  rw [toTrio_toPsi] at path
  cases path with
  | single step => exact ⟨_,step,by rw [toPsi_toTrio]⟩
  | tail rest step =>
    refine ⟨_,step,?_⟩
    simpa using ((reverse_reach _ _).mpr rest).to_reflTransGen

theorem rank (a : exbOT.State) :
    Rewrite.rank bm4_wf (toTrio a) = Rewrite.rank exbOT_wf a :=
  graph.rank descent a

theorem rank_eq_val (a : exbOT.State) :
    Rewrite.rank bm4_wf (toTrio a) = Term.val a.1 :=
  graph.rank_eq_val descent a

theorem matrix_rank (M : trio.State) :
    Rewrite.rank bm4_wf M = Term.val (toPsi M).1 := by
  simpa using rank_eq_val (toPsi M)

theorem not_one_step :
    ¬ ∀ a b, exbOT.Rel b a → trio.Rel (toTrio b) (toTrio a) :=
  graph.not_preserves

/-- The zero-copy expansion of the matrix for ψ₀(Ω_ω) is empty.
All one-step expansions of the corresponding term are nonempty. -/
theorem reverse_not_one_step :
    ¬ ∀ M N, trio.Rel N M → exbOT.Rel (toPsi N) (toPsi M) := by
  intro h
  have step := h Witness.highM (trio.step Witness.highM 0) ⟨(by intro e;cases e),0,rfl⟩
  have eq := (graph Witness.high Witness.highM).mpr Witness.high_val
  have hi := congrArg toPsi eq
  rw [toPsi_toTrio] at hi
  rw [← hi] at step
  obtain ⟨_,k,hk⟩ := step
  have bad := congrArg Subtype.val hk
  have empty : (toPsi (trio.step Witness.highM 0)).1 = Term.nil := by decide
  rw [empty] at bad
  change Term.nil = Term.fs (Term.cons .nil (Term.psi Term.tw .nil) .nil) _ at bad
  have d : Term.dom (Term.psi Term.tw .nil) = Term.tw := by decide
  rw [Term.fs,d,if_neg (by decide),if_neg (by decide),if_pos rfl] at bad
  contradiction

noncomputable def standardGoals :
    TransGoals (fun _ : Unit => exbOT) (fun _ => trio) (fun _ _ => True)
      (fun _ => toTrio) := by
  rw [toTrio_eq]
  exact goals descent evalCof

noncomputable def reverseGoals :
    TransGoals (fun _ : Unit => trio) (fun _ => exbOT) (fun _ _ => True)
      (fun _ => toPsi) where
  sourceEn := standardGoals.targetEn
  sourceJa := standardGoals.targetJa
  targetEn := standardGoals.sourceEn
  targetJa := standardGoals.sourceJa
  preserves := .refuted fun h => reverse_not_one_step fun M N => h () M N trivial trivial
  commutes := .refuted (by
    rintro ⟨ρ,h⟩
    apply reverse_not_one_step
    rintro M _ ⟨hne,k,rfl⟩
    exact ⟨fun he => hne ((h ()).2 M trivial he),ρ () k,((h ()).1 M k trivial).2⟩)
  injective := .proved fun _ _ _ _ _ h => equivalence.symm.injective h
  surjective := .proved fun _ a => ⟨toTrio a,trivial,toPsi_toTrio a⟩
  cofinal := .proved (by
    intro _ M _ a step
    obtain ⟨N,hn,hr⟩ := reverse_cofinal M a step
    exact ⟨N,trivial,hn,hr⟩)
  rank := .proved fun _ => ⟨bm4_wf,exbOT_wf,fun M _ => by
    simpa using (rank (toPsi M)).symm⟩

open Googology.Trans.BMS

def toAll (a : exbOT.State) : (bmsAllL 2).State := embed (toTrio a)

theorem image (M : Mat) : (∃ a, toAll a = asBms M) ↔ Std M ∧ M ≠ SRO := by
  unfold toAll
  rw [toTrio_eq]
  exact raw_image descent evalCof M

noncomputable def allGoals :
    TransGoals (fun _ : Unit => exbOT) (fun _ => bmsAllL 2) (fun _ _ => True)
      (fun _ => toAll) := by
  unfold toAll
  rw [toTrio_eq]
  exact goalsAll descent evalCof

#guard (toTrio Witness.low).1 == [(0,0,0),(1,0,0)]
#guard (toTrio Witness.high).1 == [(0,0,0),(1,1,1)]
#guard (toPsi Witness.highM).1 == Witness.high.1

#print axioms descent
#print axioms evalCof
#print axioms order
#print axioms reverseGoals
#print axioms graph
#print axioms equivalence
#print axioms rank_eq_val
#print axioms standardGoals
#print axioms allGoals

end Ytosk.Inverse.Correspondence
