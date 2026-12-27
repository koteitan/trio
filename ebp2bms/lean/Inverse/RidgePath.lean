import Inverse.Ridge

/-! # The bounded search hits the (221) endpoint and all its finite staircases -/
namespace Ytosk.Inverse.Ridge
open T Relation Forest Witness Graft
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
variable {M N : Mat} {x y t : T} {n k : Nat}

/-- The greedy search follows the same finite path throughout [x,y]. -/
def guide (N : Mat) (x y : T) : Mat → List Nat → Bool
  | M,[] => decide (M = N)
  | M,n::ns => (decide (M = SRO) || decide (y < evaluate M)) &&
      (List.range n).all (fun i => decide (evaluate (expand M i) < x)) &&
      guide N x y (expand M n) ns

theorem follow {B : Mat} {ns : List Nat} (hg : guide N x y M ns = true) (hx : x ≤ t)
    (hy : t ≤ y) (ht : t ≤ evaluate N) (hf : Search.Succeeds t B N) (hs : Std M) :
    (M = SRO ∨ t ≤ evaluate M) ∧ Search.Succeeds t B M := by
  induction ns generalizing M with
  | nil =>
    simp [guide] at hg
    subst M; exact ⟨.inr ht,hf⟩
  | cons n ns ih =>
    simp only [guide,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
      List.mem_range] at hg
    obtain ⟨⟨hm,hb⟩,hg⟩ := hg
    obtain ⟨hl,hr⟩ := ih hg (.exp n hs)
    refine ⟨hm.imp_right (fun h => hy.trans h.le),
      Search.raise ?_ (hl.resolve_left (expand_ne_SRO hs n)) ?_⟩
    · rintro ⟨h,e⟩
      exact (hy.trans_lt (hm.resolve_left h)).ne e.symm
    intro i hi he
    rcases hi.eq_or_lt with rfl|hi
    · exact hr
    exact ((hb i hi).not_ge (hx.trans he)).elim

theorem high : Gaps.High highM.1 := by
  have h0 := std_take (Std.exp 1 Std.sro) 3 (by decide)
  have h1 := std_take (Std.exp 2 h0) 3 (by decide)
  have h2 := std_take (Std.exp 2 h1) 3 (by decide)
  have h3 := std_take (Std.exp 2 h2) 3 (by decide)
  have ex : Principal.standard (highM.1 ++ [(1,1,1)]) := ⟨h3,by decide⟩
  have s : Graft.Seed highM.1 (Snoc.arg highM.1) := Series.seed 0
  have hL : ∀ x, Low.Large highM.1 x :=
    Gaps.large (k := 0) (x := wT) (by decide) (by decide)
  have hB : Gaps.Base highM.1 := ⟨s,fun n => hL (natT n)⟩
  exact ⟨⟨⟨hB,hL,ex,Sibling.limit_std s.atomic (by decide) (by decide) ex⟩,
    by decide,by decide,by decide⟩,le_rfl⟩

def summit : trio.State := ⟨_,high.next⟩

def path := [1,1,2,1,2,1,2,2]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked : guide summit.1 (Woods.ceiling Lift.W) (ceiling Lift.W) SRO path = true := by decide

theorem summit_eval : evaluate summit.1 = ceiling Lift.W := value high

def step (n : Nat) := trio.step summit n

theorem step_eval (n : Nat) : evaluate (step (n+2)).1 = Low.val Lift.W (Om (natT (n+2))) := by
  change evaluate (expand (limit highM.1) (n+2)) = _
  rw [exact_step high,value high,limit_fs]; rfl

theorem strict : StrictMono (fun n => evaluate (step n).1) := by
  apply strictMono_nat_of_lt_succ
  intro n
  match n with
  | 0 => decide
  | 1 => decide
  | n+2 =>
    change evaluate (expand (limit highM.1) (n+2)) < evaluate (expand (limit highM.1) (n+1+2))
    rw [exact_step high,exact_step high,value high]
    exact increasing _ (Nat.lt_succ_self _)


theorem navigate {B : Mat} (hl : Woods.ceiling Lift.W ≤ t) (hu : t ≤ evaluate summit.1)
    (hb : Search.Succeeds t B summit.1) : Search.Succeeds t B SRO :=
  (follow checked hl (hu.trans_eq summit_eval) hu hb .sro).2

theorem find (n : Nat) :
    Search.Succeeds (evaluate (step (n+2)).1) (step (n+2)).1 SRO := by
  have hu : evaluate (step (n+2)).1 < evaluate summit.1 := desc high _
  have hl : Woods.ceiling Lift.W ≤ evaluate (step (n+2)).1 :=
    (strict.monotone (by omega : 2 ≤ n+2))
  apply navigate hl hu.le
  apply Search.raise (n := n+2) (fun h => hu.ne h.2.symm) le_rfl
  intro i hi he
  rcases hi.eq_or_lt with rfl|hi
  · exact ⟨1,by rw [searchFrom,if_pos ⟨(step _).2.2,rfl⟩]; rfl⟩
  exact ((strict hi).not_ge he).elim

theorem reached {A : trio.State} (ho : isOT (evaluate A.1) = true)
    (hf : Search.Succeeds (evaluate A.1) A.1 SRO) :
    ∃ a : exbOT.State, readTerm a.1 = evaluate A.1 ∧ Criterion.Hit a A := by
  have hv := val_lt_Om1 (evaluate_val A.2.1 A.2.2)
  let a : exbOT.State := ⟨writeTerm (evaluate A.1),(read_ot _).mp (by rw [read_write]; exact ho),
    (read_lt _ _).mp (by rw [read_write]; exact hv)⟩
  have he : readTerm a.1 = evaluate A.1 := read_write _
  refine ⟨a,he,?_⟩
  unfold Criterion.Hit search
  rw [he]; exact hf

theorem hit : ∃ a : exbOT.State, readTerm a.1 = ceiling Lift.W ∧ Criterion.Hit a summit := by
  rw [← summit_eval]
  apply reached (bounds high).1
  apply navigate (by rw [summit_eval]; decide) le_rfl
  exact ⟨1,by rw [searchFrom,if_pos ⟨summit.2.2,rfl⟩]⟩

theorem hits (n : Nat) :
    ∃ a : exbOT.State, readTerm a.1 = Low.val Lift.W (Om (natT (n+2))) ∧
      Criterion.Hit a (step (n+2)) := by
  rw [← step_eval]
  exact reached (by rw [step_eval]; exact Levels.stairs_ot high _) (find n)

theorem pass {a : exbOT.State} (h : Criterion.Hit a summit) : Criterion.Test a summit := by
  have hv := val_unique h.sound (evaluate_val summit.2.1 summit.2.2)
  intro b hb d
  have hl := (read_lt _ _).mpr hb
  rw [hv] at hl
  obtain ⟨m,hm⟩ := cofinal high ((read_ot _).mpr b.2.1) hl
  obtain ⟨c,hc,hh⟩ := hits (m+d)
  rw [← step_eval] at hc
  refine ⟨c,_,hh,Term.le_iff_lt_or_eq.mpr (.inl ((read_lt _ _).mp ?_)),(read_lt _ _).mp ?_,
    Criterion.not_lex (BMRank.le (expansion_reach summit (show d ≤ m+d+2 by omega)))⟩
  · rw [hc]; exact hm.trans (strict (by omega : m < m+d+2))
  rw [hc,hv]; exact desc high _

#print axioms hit
#print axioms hits
#print axioms pass
end Ytosk.Inverse.Ridge
