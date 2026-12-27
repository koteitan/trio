import Inverse.IndexGapDomain

/-! # googology-lean goal record for the extension to the first fundamental sequences -/
namespace Ytosk.Inverse.Index.Extension
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
variable {M N P : Mat} {j i n d : Nat} {a b c : exbOT.State} {α β γ : Term}
open Googology.Goals Relation
open TrioCofPsi (psiOmega)
variable (X : exbE0.State)
open TrioSucc (auState sX sR sI sZ ladder towerT towerMatrix)
open Witness (low lowM num)
variable (Y : exbE0.State)



instance domainDecidable (a : exbOT.State) : Decidable (Domain a) :=
  decidable_of_iff ((convert? a.1).isSome = true) (by
    rw [Option.isSome_iff_exists]
    constructor
    · rintro ⟨M,hm⟩
      obtain ⟨b,hb,he,_⟩ := convert_iff.mp hm
      exact (Subtype.ext he : a = b).symm ▸ hb
    exact fun ha => ⟨_,convert_iff.mpr ⟨a,ha,rfl,rfl⟩⟩)

/-- TransGoals takes a function on the ambient type. Its propositions only use
values on Domain. The executable entry point returning none is convert?. -/
def asGoal (a : exbOT.State) : (bmsAllL 2).State :=
  if h : Domain a then raw a h else embed (Witness.zeros 0)

theorem asGoal_eq (h : Domain a) : asGoal a = raw a h := dif_pos h

theorem asGoal_agrees (h : convert? a.1 = some M) : (asGoal a).1 = toL M := by
  obtain ⟨b,hb,he,rfl⟩ := convert_iff.mp h
  obtain rfl : a = b := Subtype.ext he
  rw [asGoal_eq hb];rfl

theorem injective : ∀ (_ : Unit) (a b : exbOT.State),
    Domain a → Domain b → asGoal a = asGoal b → a = b := by
  intro _ a b ha hb he
  rw [asGoal_eq ha,asGoal_eq hb] at he
  exact (search ha).inj ((embed_injective he).symm ▸ search hb)

theorem not_preserves : ¬ (∀ (_ : Unit) (a b : exbOT.State),
    Domain a → Domain b → exbOT.Rel b a → (bmsAllL 2).Rel (asGoal b) (asGoal a)) := by
  intro h
  let X := next omegaIndex
  have hr : exbOT.Rel (trioSource omegaIndex) (trioSource X) :=
    ⟨(by intro he;cases he),0,(member_zero _).symm⟩
  have hh := h () _ _ (source X) (source omegaIndex) hr
  rw [asGoal_eq (source X),asGoal_eq (source omegaIndex),raw_source X (by decide),
    raw_source omegaIndex (by decide)] at hh
  obtain ⟨_,n,hn⟩ := hh
  exact (trioSource_succ_gap X omegaIndex rfl (by decide) (by decide) n).ne
    (congrArg Subtype.val hn)

theorem not_commutes : ¬ (∃ ρ : Unit → Nat → Nat, ∀ i,
    (∀ (a : exbOT.State) k, Domain a → Domain (exbOT.step a k) ∧
      asGoal (exbOT.step a k) = (bmsAllL 2).step (asGoal a) (ρ i k)) ∧
    (∀ a, Domain a → (bmsAllL 2).halted (asGoal a) → exbOT.halted a)) := by
  rintro ⟨ρ,h⟩
  obtain ⟨_,⟨_,n,rfl⟩,hd⟩ := escapes zero 0
  exact hd (((h ()).1 _ n (member_dom zero 1)).1)

theorem not_surjective : ¬ (∀ (_ : Unit) C, ∃ a, Domain a ∧ asGoal a = C) := by
  intro h
  obtain ⟨C,_,hh⟩ := misses zero 0
  obtain ⟨a,ha,he⟩ := h () C
  exact hh a ha ((asGoal_eq ha).symm.trans he)

theorem not_globally_cofinal : ¬ (∀ (_ : Unit) a, Domain a →
    ∀ C, (bmsAllL 2).Rel C (asGoal a) →
      ∃ b, Domain b ∧ exbOT.Rel b a ∧ ReflTransGen (bmsAllL 2).Rel C (asGoal b)) := by
  intro h
  apply not_cofinal zero 0
  intro C hc
  rw [← asGoal_eq] at hc
  obtain ⟨b,hb,hr,he⟩ := h () _ (member_dom _ _) C hc
  exact ⟨_,hb,hr,by rw [← asGoal_eq];exact he⟩

def RankGoal := ∀ (_ : Unit), ∃ (hR : exbOT.WF) (hQ : (bmsAllL 2).WF),
  ∀ a, Domain a → Rewrite.rank hQ (asGoal a) = Rewrite.rank hR a

theorem rank_goal_iff : RankGoal ↔ ∀ X : exbE0.State, Term.tw ≤ X.1 → ∀ n, 0 < n →
    (X.1 = Term.tw → 1 < n) → EqualRank _ (member_dom X n) := by
  rw [← reduction]
  constructor
  · intro h a ha
    obtain ⟨_,_,hr⟩ := h ()
    rw [EqualRank,← asGoal_eq];exact hr _ ha
  intro h _
  exact ⟨Term.exbOT_wf,bmsAllL_wf 2,fun a ha => by rw [asGoal_eq ha];exact h _ ha⟩

def checked : TransGoals (fun _ : Unit => exbOT) (fun _ => bmsAllL 2)
    (fun _ => Domain) (fun _ => asGoal) where
  sourceEn := "Extended Buchholz, TrioDom and its fundamental-sequence terms"
  sourceJa := "拡張ブーフホルツの TrioDom とその全ての基本列項"
  targetEn := exbToTrioGoals.targetEn
  targetJa := exbToTrioGoals.targetJa
  preserves := .refuted not_preserves
  commutes := .refuted not_commutes
  injective := .proved injective
  surjective := .refuted not_surjective
  cofinal := .refuted not_globally_cofinal
  rank := .todo

#print axioms checked
#print axioms rank_goal_iff
end Ytosk.Inverse.Index.Extension

