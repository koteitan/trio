import Inverse.IndexLevelsRank

/-! # The endpoint at epsilon zero and localizing the rank problem -/
namespace Ytosk.Inverse.Index.Shield
open T Forest Relation
variable {M P : Mat} {i j k r L p n q d e : Nat} {F : Nat → Prop}
variable {ρ : Valn} {rk : Bool → Nat → Nat} {x y a b c s : T}
open BMRank (rank value Correct)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Googology.Goals
variable {A B : trio.State} {f : Nat → Nat} {m : Nat}
open Term (exbOT exbOT_wf)
open Grove
variable {α : exbOT.State}

theorem towers (h : Tiny x) : ∃ n, x < bound (n+2) := by
  have ho : Term.OT (writeTerm x) := (read_ot _).mp (by rw [read_write];exact h.1)
  have hl : writeTerm x < te0 := (read_lt _ _).mp (by rw [read_write];exact h.2)
  obtain ⟨n,hn⟩ := exists_lt_twr _ (allNil_of_OT_lt_e0 _ ho hl)
  have hu : twr n < twr (n+3) := by
    have hh (m : Nat) : twr m < twr (m+1) := lt_psi_self _ (allNil_twr _) .nil
    exact Term.lt_trans (hh _) (Term.lt_trans (hh _) (hh _))
  exact ⟨n,by rw [← read_write x];exact (read_lt _ _).mpr (Term.lt_trans hn hu)⟩

theorem cofinal (ho : isOT x = true) (h : x < cap) : ∃ n, x < limit n := by
  cases x with
  | z => exact ⟨0,z_lt_psi _ _ _⟩
  | psi s b c =>
    have hp := ((psi_lt_psi_z_iff.mp h).resolve_left (not_lt_z _))
    cases b with
    | z => exact ⟨0,psi_lt_psi.mpr (.inr (.inl ⟨hp.1,z_lt_psi _ _ _⟩))⟩
    | psi u v w =>
      have he : u < E0 := (psi_lt_psi_z_iff.mp hp.2).resolve_right fun h => not_lt_z _ h.2
      obtain ⟨n,hn⟩ := towers ⟨isOT_sub (isOT_arg ho),he⟩
      exact ⟨n,psi_lt_psi.mpr (.inr (.inl ⟨hp.1,psi_lt_psi.mpr (.inl hn)⟩))⟩

def endpoint : exbOT.State :=
  ⟨writeTerm cap,(read_ot _).mp (by rw [read_write];exact cap_ot),
    (read_lt _ _).mp (by rw [read_write];decide)⟩

theorem supremum : value cap = ⨆ n : Nat, Order.succ (value (limit n)) := by
  refine le_antisymm (le_of_forall_lt (fun α h => ?_)) (Ordinal.iSup_le fun n =>
    Order.succ_le_iff.mpr ((BMRank.value_lt (limit_ot n) cap_ot).mpr (limit_lt n)))
  obtain ⟨a,ha⟩ := Common.terms.surjective ⟨α,h.trans (Common.term_below endpoint)⟩
  have he : value (readTerm a.1) = α := by rw [value,write_read];exact congrArg Subtype.val ha
  rw [← he] at h ⊢
  have ho := (read_ot _).mpr a.2.1
  obtain ⟨n,hn⟩ := cofinal ho ((BMRank.value_lt ho cap_ot).mp h)
  rw [Ordinal.lt_iSup_iff]
  exact ⟨n,Order.lt_succ_iff.mpr ((BMRank.value_lt ho (limit_ot n)).mpr hn).le⟩

theorem rank_sup : rank top = ⨆ n : Nat, Order.succ (rank (line n)) := by
  refine le_antisymm ?_ (Ordinal.iSup_le fun n => Order.succ_le_iff.mpr
    (BMRank.decrease (show trio.Rel (line n) top from ⟨(by decide : top.1 ≠ []),n+1,rfl⟩)))
  apply le_of_forall_lt
  intro α h
  obtain ⟨B,hb,_⟩ := Common.realizes top h.le
  obtain ⟨n,hn⟩ := exists_line (below (hb.trans_lt h))
  rw [Ordinal.lt_iSup_iff]
  exact ⟨n,Order.lt_succ_iff.mpr (hb.symm.le.trans hn)⟩

theorem line_rank_iff : TrioRankAt (towerIndex n) ↔ rank (line n) = value (limit n) := by
  unfold TrioRankAt
  rw [← embed_eq,← original_line,Rewrite.rank_def exbOT_wf,Term.rank_exbOT_eq_val]
  have hv : readTerm (trioSource (towerIndex n)).1 = limit n := rfl
  rw [← hv,value,write_read,rank,bm4_rank]
  rfl

theorem rank_top (h : ∀ n, TrioRankAt (towerIndex n)) : rank top = value cap := by
  rw [rank_sup,supremum]
  exact congrArg iSup (funext fun n => congrArg Order.succ (line_rank_iff.mp (h n)))

theorem at_original (X : exbE0.State) (hx : X.1 ≠ .nil) :
    TrioRankAt X ↔ Correct (state X) := by
  unfold TrioRankAt Correct
  rw [← embed_eq,Rewrite.rank_def exbOT_wf,Term.rank_exbOT_eq_val]
  have hv : evaluate (state X).1 = readTerm (trioSource X).1 := Index.eval X hx
  rw [hv,value,write_read,and_iff_right ((read_ot _).mpr (trioSource X).2.1),rank,bm4_rank]
  rfl

theorem original_rank (h : Earlier top) (X : exbE0.State) (hx : X.1 ≠ .nil) :
    TrioRankAt X :=
  (at_original X hx).mpr (BMRank.of_tree (h _ (BMRank.rank_lt_iff.mp (original X))))

theorem tree (h : Earlier top) : Stack.Tree top.1 cap := by
  have ha : Atomic top.1 := by
    refine ⟨by decide,fun i hi hl => ?_⟩
    change i < 5 at hl
    interval_cases i <;> decide
  have hc : Certified top.1 := by
    have hv := (Weak.atomic_root ha top.2.1 top.2.2).symm.trans value_top
    apply BMRank.certified_of_rank h ha
    · rw [hv];exact cap_ot
    rw [← BMRank.principal,hv]
    exact rank_top fun n => original_rank h _ (by simp [towerIndex,twr])
  rwa [← value_top]


theorem earlier_iff : Earlier top ↔ Stack.Tree top.1 cap :=
  ⟨tree,fun h _ ha => h.path top rfl ha.to_reflTransGen⟩

theorem earlier_iff_pure : Earlier top ↔ ∀ A : trio.State, Pure A.1 → Certified A.1 :=
  ⟨fun h A hp => h A (BMRank.rank_lt_iff.mp (pure_iff.mp hp)),
    fun h A ha => h A (below (BMRank.lt ha))⟩

theorem candidate_iff (h : Earlier A) (he : rank A = Term.val α.1) :
    Pure A.1 ↔ readTerm α.1 < cap := by
  have ho := (read_ot _).mpr α.2.1
  rw [← BMRank.value_lt ho cap_ot,value,write_read,← he]
  refine ⟨fun hp => earlier_cap hp h,fun ht => ?_⟩
  by_contra hn
  have hh := le_of_not_gt (mt pure_iff.mpr hn)
  have hs : Earlier top := fun B hb => h B (BMRank.rank_lt_iff.mp ((BMRank.lt hb).trans_le hh))
  have hu := rank_top fun n => original_rank hs (towerIndex n) (by simp [towerIndex,twr])
  exact ht.not_ge (hu.symm.le.trans hh)

end Ytosk.Inverse.Index.Shield
#print axioms Ytosk.Inverse.Index.Shield.at_original
#print axioms Ytosk.Inverse.Index.Shield.rank_top
#print axioms Ytosk.Inverse.Index.Shield.earlier_iff
#print axioms Ytosk.Inverse.Index.Shield.candidate_iff
