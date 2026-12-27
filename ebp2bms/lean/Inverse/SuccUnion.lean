import Inverse.SuccDecode

/-! # Adding successor tower children to the order embedding -/
namespace Ytosk.Inverse.Index.SuccTower
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open Extension (next member)
variable {M P N Q : Mat} {ρ : Valn} {a b s x y : T} {n m d p r i j k t : Nat}
variable (X : exbE0.State)

open BMRank (rank)
open Relation
open Extension (member_dom)
variable {c e : exbOT.State} {D E : trio.State} {α : Term} {u v : Input}


def Input.upper (u : Input) := source u.index u.level
theorem Input.old (u : Input) : Extension.Domain u.upper := member_dom _ _
theorem Input.rel (u : Input) : exbOT.Rel u.term u.upper := by
  refine ⟨?_,u.step,rfl⟩
  change (member _ _).1 ≠ .nil
  rw [Extension.member_eq];intro h;cases h

theorem Input.below (u : Input) :
    readTerm u.term.1 < readTerm u.upper.1 ∧
    rank u.image < rank (Extension.output _ u.old) :=
  ⟨(source_reach _ _).mp (.single u.rel),Extension.raw_reach.mp (child_step _ _ _)⟩

theorem Input.above (u : Input) :
    readTerm (member (next u.index) u.level).1 < readTerm u.term.1 ∧
    rank (output u.index u.level) < rank u.image := by
  rcases u with ⟨X,n,j⟩
  have hf : copy X n 0 = output X n := first X n
  have hl := (strict X n).monotone (Nat.zero_le j)
  change evaluate (rawStep X n 0) ≤ evaluate (rawStep X n j) at hl
  rw [← copy_eq,hf,output,OmegaTower.hit_eval (Extension.member_hit (next X) n)] at hl
  refine ⟨hl.trans_lt (raw_between X n j).1,?_⟩
  change rank (output X n) < rank (child X n j)
  rw [← hf]
  exact (BMRank.le (expansion_reach _ (Nat.succ_le_succ (Nat.zero_le j)))).trans_lt (middle X n j).1

theorem Input.before (u : Input) (hc : Extension.Domain c) (hlt : c.1 < u.upper.1) :
    readTerm c.1 < readTerm u.term.1 ∧ rank (Extension.output _ hc) < rank u.image := by
  have h := Extension.prev_bound (next u.index) u.level hc hlt
  refine ⟨((read_le _ _).mpr h).trans_lt u.above.1,lt_of_le_of_lt ?_ u.above.2⟩
  rcases Term.le_iff_lt_or_eq.mp h with h|h
  · exact (Extension.strict _ _ h).le
  obtain rfl : c = member (next u.index) u.level := Subtype.ext h
  exact le_rfl

theorem Input.after (u : Input) (hc : Extension.Domain c) (hle : u.upper.1 ≤ c.1) :
    readTerm u.term.1 < readTerm c.1 ∧ rank u.image < rank (Extension.output _ hc) := by
  refine ⟨u.below.1.trans_le ((read_le _ _).mpr hle),lt_of_lt_of_le u.below.2 ?_⟩
  rcases Term.le_iff_lt_or_eq.mp hle with h|h
  · exact (Extension.strict _ _ h).le
  obtain rfl : c = u.upper := Subtype.ext h.symm
  exact le_rfl

theorem Input.fresh (u : Input) : ¬ Extension.Domain u.term := by
  intro h
  exact lt_irrefl _ (u.before h ((read_lt _ _).mp u.below.1)).1

theorem Input.same (he : u.upper.1 = v.upper.1) : u.index = v.index ∧ u.level = v.level := by
  unfold upper source at he
  rw [Extension.member_eq,Extension.member_eq] at he
  have ht := (Term.cons.inj he).2.1
  have hh := congrArg Extension.depth ht
  rw [Extension.depth_eq,Extension.depth_eq] at hh
  rw [TrioSucc.towerT,TrioSucc.towerT] at ht
  have hi := congrArg (fun t => init (readTerm t)) (Term.cons.inj ht).1
  simp only [at_next,init_succ] at hi
  exact ⟨Subtype.ext (by simpa only [write_read] using congrArg writeTerm hi),Nat.succ.inj (Nat.succ.inj hh)⟩

theorem steps_strict (n : Nat) :
    StrictMono (fun j => readTerm (exbOT.step (source X n) j).1) ∧
    StrictMono (fun j => rank (child X n j)) :=
  ⟨strictMono_nat_of_lt_succ fun j => (raw_between X n j).2.trans (raw_between X n (j+1)).1,
   strictMono_nat_of_lt_succ fun j => (middle X n j).2.trans (middle X n (j+1)).1⟩


theorem Input.order (u v : Input) :
    rank u.image < rank v.image ↔ readTerm u.term.1 < readTerm v.term.1 := by
  rcases Term.lt_trichotomy u.upper.1 v.upper.1 with h|h|h
  · have hh := v.before u.old h
    exact iff_of_true (u.below.2.trans hh.2) (u.below.1.trans hh.1)
  · obtain ⟨hi,hl⟩ := same h
    rcases u with ⟨X,n,j⟩
    rcases v with ⟨Y,m,i⟩
    change X = Y at hi
    change n = m at hl
    subst Y m
    exact (steps_strict X n).2.lt_iff_lt.trans (steps_strict X n).1.lt_iff_lt.symm
  have hh := u.before v.old h
  exact iff_of_false (v.below.2.trans hh.2).not_gt (v.below.1.trans hh.1).not_gt

theorem Input.cross (u : Input) (hc : Extension.Domain c) :
    (rank (Extension.output _ hc) < rank u.image ↔ readTerm c.1 < readTerm u.term.1) ∧
    (rank u.image < rank (Extension.output _ hc) ↔ readTerm u.term.1 < readTerm c.1) := by
  rcases Term.lt_trichotomy c.1 u.upper.1 with h|h|h
  · obtain ⟨ht,hr⟩ := u.before hc h
    exact ⟨iff_of_true hr ht,iff_of_false hr.not_gt ht.not_gt⟩
  all_goals
    obtain ⟨ht,hr⟩ := u.after hc (Term.le_iff_lt_or_eq.mpr (by first | exact .inl h | exact .inr h.symm))
    exact ⟨iff_of_false hr.not_gt ht.not_gt,iff_of_true hr ht⟩

inductive Graph : exbOT.State → trio.State → Prop
  | old (c : exbOT.State) (hc : Extension.Domain c) : Graph c (Extension.output c hc)
  | step (u : Input) : Graph u.term u.image

theorem Graph.order (h : Graph c D) (g : Graph e E) :
    rank D < rank E ↔ readTerm c.1 < readTerm e.1 := by
  cases h <;> cases g
  · rw [Extension.order,read_lt]
  · exact (Input.cross _ _).1
  · exact (Input.cross _ _).2
  exact Input.order _ _

theorem Graph.reach (h : Graph c D) (g : Graph e E) :
    TransGen (bmsAllL 2).Rel (embed D) (embed E) ↔ TransGen exbOT.Rel c e := by
  rw [Extension.raw_reach,h.order g,source_reach]

theorem Graph.compare_rank (h : Graph c D) (g : Graph e E) :
    Rewrite.rank (bmsAllL_wf 2) (embed D) < Rewrite.rank (bmsAllL_wf 2) (embed E) ↔
    Rewrite.rank Term.exbOT_wf c < Rewrite.rank Term.exbOT_wf e := by
  rw [embed,embed,← bm4_rank,← bm4_rank,Rewrite.rank_def Term.exbOT_wf,Rewrite.rank_def Term.exbOT_wf,
    Term.rank_exbOT_eq_val,Term.rank_exbOT_eq_val]
  exact ((h.order g).trans (read_lt _ _)).trans ⟨Term.val_lt_val c.2.1 e.2.1,Term.lt_of_val_lt_OT c.2.1 e.2.1⟩


def combined? (t : Term) : Option Mat := (Extension.convert? t).or (decode? t)

theorem Graph.convert (h : Graph c D) : combined? c.1 = some D.1 := by
  cases h with
  | old c hc =>
    rw [combined?,Extension.convert_iff.mpr ⟨c,hc,rfl,rfl⟩];rfl
  | step u =>
    have hn : Extension.convert? u.term.1 = none := by
      cases hx : Extension.convert? u.term.1 with
      | none => rfl
      | some M =>
        obtain ⟨v,hv,he,_⟩ := Extension.convert_iff.mp hx
        exact (u.fresh ((show u.term = v from Subtype.ext he).symm ▸ hv)).elim
    rw [combined?,hn,decode_iff.mpr ⟨u,rfl,rfl⟩];rfl

theorem combined_iff :
    combined? α = some M ↔ ∃ c D, Graph c D ∧ c.1 = α ∧ D.1 = M := by
  constructor
  · unfold combined?
    cases he : Extension.convert? α with
    | none =>
      intro h
      obtain ⟨u,rfl,rfl⟩ := decode_iff.mp (show decode? α = some M from h)
      exact ⟨_,_,.step u,rfl,rfl⟩
    | some N =>
      intro h
      obtain rfl : N = M := Option.some.inj h
      obtain ⟨c,hc,rfl,rfl⟩ := Extension.convert_iff.mp he
      exact ⟨_,_,.old c hc,rfl,rfl⟩
  rintro ⟨c,D,h,rfl,rfl⟩
  exact h.convert

theorem Graph.iff : Graph c D ↔ combined? c.1 = some D.1 := by
  refine ⟨convert,fun h => ?_⟩
  obtain ⟨a,A,g,ha,hA⟩ := combined_iff.mp h
  obtain rfl : a = c := Subtype.ext ha
  obtain rfl : A = D := Subtype.ext hA
  exact g

theorem Graph.val (h : Graph c D) : Val D.1 (readTerm c.1) := by
  cases h with
  | old c hc => exact (Extension.correct hc).2
  | step => exact child_val _ _ _

theorem domain (c : exbOT.State) :
    (∃ D, Graph c D) ↔ Extension.Domain c ∨ ∃ X n, exbOT.Rel c (source X n) := by
  constructor
  · rintro ⟨D,h⟩
    cases h with
    | old _ h => exact .inl h
    | step u => exact .inr ⟨_,_,u.rel⟩
  rintro (hc|⟨X,n,_,j,rfl⟩)
  · exact ⟨_,.old c hc⟩
  exact ⟨_,.step ⟨X,n,j⟩⟩

#print axioms combined_iff
#print axioms Graph.reach
#print axioms Graph.compare_rank
#print axioms Graph.val
#print axioms domain
end Ytosk.Inverse.Index.SuccTower
