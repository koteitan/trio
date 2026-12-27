import Inverse.LowCut

/-! # Eventual success of the SRO search, and a direct inverse clause for (110) -/
namespace Ytosk.Inverse.Low
open T Relation Forest Graft Witness
open Stack (Tree Roots)
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {P M : Mat} {b x : T} {D N A : trio.State} {a : exbOT.State}

def path := [1,1,2,1,2,1,2,2,2,2]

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
  apply Search.exact_iff.mpr
  intro a _
  rcases le_or_gt (readTerm a.1) (ceiling Lift.W) with hl|hl
  · exact exact_below hl
  exact h a hl

theorem down (P : Mat) (he : standard (put P N.1)) (h : BMRank.rank D ≤ BMRank.rank N) :
    standard (put P D.1) := by
  induction N using WellFounded.induction bm4_wf with
  | h N ih =>
    rcases h.eq_or_lt with hh|hh
    · rwa [Common.injective hh]
    have hn : N.1 ≠ [] := by intro hz; rw [BMRank.empty hz] at hh; exact not_lt_zero hh
    have step (i : Nat) : standard (expand (put P N.1) i) :=
      ⟨.exp _ he.1,expand_ne_SRO he.1 _⟩
    by_cases hz : col N.1 (N.1.length-1) = (0,0,0)
    · apply ih (trio.step N 1) ⟨hn,1,rfl⟩ _ (Criterion.lex_le (Peel.at_zero (Peel.lex.mp hh) hn hz))
      have hh' := step 1
      rw [duplicate _ hn hz,series] at hh'
      rw [show (trio.step N 1).1 = expand N.1 1 from rfl,form]
      simpa using hh'
    rw [BMRank.eqn N hn,Ordinal.lt_iSup_iff] at hh
    obtain ⟨i,hi⟩ := hh
    apply ih (trio.step N i) ⟨hn,i,rfl⟩ _ (Order.lt_succ_iff.mp hi)
    have hh' := step i
    rw [move _ (Peel.move N hn hz)] at hh'
    exact hh'

theorem attach (s : Graft.Seed P b) (h : Large P (Om one)) (ha : A.1 = limit P)
    (hd : BMRank.rank D < BMRank.rank A) :
    standard (put P D.1) ∧ TRIO.seqlex (put P D.1) A.1 ∧
      Tree (put P D.1) (val b (evaluate D.1)) := by
  have hs : standard (limit P) := ha ▸ A.2
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hh : A.1 ≠ [] := ha.symm ▸ (limit_atomic s.atomic).1
  rw [BMRank.eqn A hh,Ordinal.lt_iSup_iff] at hd
  obtain ⟨n,hn⟩ := hd
  have hr := Order.lt_succ_iff.mp hn
  have hx : (trio.step A (n+1)).1 = put P (trio.step A n).1 := by
    change expand A.1 _ = put P (expand A.1 _)
    rw [ha,limit_step s.atomic hi]
  have ht : standard (put P D.1) := down P (hx ▸ (trio.step A (n+1)).2) hr
  have hm : (trio.step A n).1 = expand (limit P) n := by change expand A.1 n = _; rw [ha]
  have hc := limit_kid s h hs n
  have hy : hc.cut.Inside D := by
    change ReflTransGen trio.Rel D _
    have he : hc.cut.last = trio.step A n := Subtype.ext hm.symm
    rw [he]
    rcases hr.eq_or_lt with he|he
    · rw [Common.injective he]
    exact (BMRank.rank_lt_iff.mp he).to_reflTransGen
  have hv := hc.path hc.cut.last rfl hy
  have hb : evaluate D.1 ≤ tower b n := (hc.cut.upper hy).trans_eq hc.eval
  refine ⟨ht,?_,build hv s (h.mono (val_lt_Om1 (Tower.val hv)).le) ((tower_below b n).mono hb) ht⟩
  rw [ha,form,limit,diag,List.append_assoc,TRIO.seqlex_append_cancel]
  refine .inr ⟨rfl,?_⟩
  have hh' := Principal.head D
  cases hd : D.1 with
  | nil => exact TRIO.seqlex_nil_iff.mpr (by simp)
  | cons c M =>
    rw [hd] at hh'
    change c = (0,0,0) at hh'
    subst c; exact .inl (by simp [TRIO.collt])

theorem run_put (hd : TRIO.seqlex D.1 summit) :
    segment.run? (writeTerm (val Lift.W (evaluate D.1))) = some (put highM.1 D.1) := by
  obtain ⟨hs,hl,ht⟩ := attach (A := segment.last) (D := D) (Series.seed 0) high_large rfl
    (Peel.lex.mpr hd)
  refine segment.run_iff.mpr ⟨⟨⟨_,hs⟩,rfl,(BMRank.rank_lt_iff.mp (Peel.lex.mpr hl)).to_reflTransGen⟩,?_⟩
  rw [read_write]; exact Tower.val ht

#print axioms checked
#print axioms exact_iff
#print axioms run_put
end Ytosk.Inverse.Low
