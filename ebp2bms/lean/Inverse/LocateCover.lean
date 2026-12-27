import Inverse.LocateSecond

/-! # The lower bound on the BMS rank uses cofinality alone -/
namespace Ytosk.Inverse.Locate
open T Forest Relation
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {P Q M N : Mat} {a b : exbOT.State} {D E : trio.State} {i j n k : Nat}
open BMRank (rank)
variable {c : Cursor} {x : T}

/-- Every proper prefix has already been passed over. -/
def Passed (x : T) (M : Mat) := ∀ i, i ≤ M.length → evaluate (M.take i) < x

theorem Passed.advance (h : Passed x c.lower) (hc : c.Valid) (hp : evaluate c.pivot < x) :
    Passed x c.right.lower := by
  rw [hc.right.2]
  intro i hi
  rcases hi.eq_or_lt with rfl|hi
  · rwa [List.take_length]
  rw [hc.pivot_len] at hi
  have h' : i ≤ c.size := by omega
  have hl : c.lower.length = c.size := by rw [Cursor.lower,List.length_take,min_eq_left hc.room.le]
  rw [hc.push,List.take_append_of_le_length (h'.trans_eq hl.symm)]
  exact h _ (h'.trans_eq hl.symm)

/-- The search only needs one prefix reaching the target, at any copy count. -/
def Reaches (x : T) (P : Mat) :=
  ∃ n i, i ≤ (expand P n).length ∧ x ≤ evaluate ((expand P n).take i)

theorem march {c : Cursor} (hc : c.Valid) (hl : Passed x c.lower) (he : c.top = P)
    (hi : i ≤ (expand P n).length) (hh : x ≤ evaluate ((expand P n).take i))
    (go : ∀ d : Cursor, d.Valid → d.top = P → Passed x d.lower → x < evaluate d.pivot →
      ∃ M, Visit (compareTerm x) d M) :
    ∃ M, Visit (compareTerm x) c M := by
  have hs : c.size < i := by
    by_contra! h
    have hu := hl i (by rw [Cursor.lower,List.length_take,min_eq_left hc.room.le];exact h)
    rw [Cursor.lower,List.take_take,min_eq_left h,Cursor.stream,he] at hu
    rcases le_total c.copies n with hv|hv
    · rw [Cursor.keep hv (by rw [← he];exact h.trans hc.room.le)] at hh
      exact hh.not_gt hu
    rw [Cursor.keep hv hi] at hu;exact hh.not_gt hu
  rcases lt_trichotomy (evaluate c.pivot) x with ht|ht|ht
  · obtain ⟨M,hM⟩ := march (c := c.right) hc.right.1 (hl.advance hc ht) he hi hh go
    exact ⟨M,.right (lt_test ht) hM⟩
  · exact ⟨_,.here (by rw [compareTerm,if_pos ht])⟩
  exact go _ hc he hl ht
termination_by i-c.size
decreasing_by change i-(c.size+1) < _;omega

def Cover (x : T) := ∀ D : trio.State, Passed x (D.1.take (D.1.length-1)) →
  x < evaluate D.1 → Reaches x D.1

theorem Cover.next (h : Cover x) (hc : c.Valid) (hl : Passed x c.lower)
    (ht : x < evaluate c.pivot) : live c.pivot ∧ Reaches x c.pivot := by
  have he : c.pivot.take (c.pivot.length-1) = c.lower := by
    rw [hc.pivot_len,Nat.add_sub_cancel,Cursor.pivot,List.take_take,min_eq_left (Nat.le_succ _)]
    rfl
  have hh := h ⟨_,hc.pivot_std⟩ (he.symm ▸ hl) ht
  refine ⟨?_,hh⟩
  intro hz
  obtain ⟨n,i,hi,hu⟩ := hh
  have hn : c.pivot ≠ [] := List.length_pos_iff.mp (by rw [hc.pivot_len];omega)
  rw [expand_zero_last hn hz,he] at hi hu
  exact hu.not_gt (hl i hi)

theorem Cover.descend (h : Cover x) (D : trio.State) (hc : c.Valid)
    (he : c.top = D.1) (hl : Passed x c.lower) (hu : Reaches x D.1) :
    ∃ M, Visit (compareTerm x) c M := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing c with
  | h D ih =>
    obtain ⟨n,i,hi,hh⟩ := hu
    apply march hc hl he hi hh
    intro d hd hd' hp ht
    obtain ⟨hv,hr⟩ := h.next hd hp ht
    have hm : TRIO.seqlex d.pivot D.1 := hd' ▸ hd.pivot_lt (hd' ▸ D.2.2)
    obtain ⟨M,hM⟩ := ih ⟨_,hd.pivot_std⟩ (BMRank.rank_lt_iff.mp (Peel.lex.mpr hm))
      (hd.left hv) rfl (by rw [hd.left_lower];exact hp) hr
    exact ⟨M,.left (gt_test ht) hv hM⟩

theorem Cover.hit (h : Cover (readTerm a.1)) : ∃ D, Hit a D := by
  by_cases hz : readTerm a.1 = z
  · exact ⟨⟨[],Interval.standard (Interval.high_step 0)⟩,found_iff.mpr (.inl ⟨by rw [hz];rfl,rfl⟩)⟩
  have hx : evaluate [] < readTerm a.1 := (z_le _).lt_of_ne (Ne.symm hz)
  have hp : Passed (readTerm a.1) start.lower := by
    change Passed _ []
    intro i _;rwa [List.take_nil]
  obtain ⟨n,t,ht,hh⟩ := below_sro_step a
  have hu : readTerm a.1 ≤ evaluate ((expand SRO n).take (expand SRO n).length) := by
    rw [List.take_length,val_unique (evaluate_val (.exp _ .sro) (expand_ne_SRO .sro _)) ht]
    exact hh.le
  suffices ∃ M, Visit (compareTerm (readTerm a.1)) start M by
    obtain ⟨M,hM⟩ := this
    exact ⟨⟨M,(hM.spec Cursor.initial).1⟩,found_iff.mpr (.inr ⟨lt_test hx,hM⟩)⟩
  apply march Cursor.initial hp rfl le_rfl hu
  intro d hd _ hl ht
  obtain ⟨hv,hr⟩ := h.next hd hl ht
  obtain ⟨M,hM⟩ := h.descend ⟨_,hd.pivot_std⟩ (hd.left hv) rfl (by rw [hd.left_lower];exact hl) hr
  exact ⟨M,.left (gt_test ht) hv hM⟩

theorem cover_of_cof (h : EvalCof) (a : exbOT.State) : Cover (readTerm a.1) := by
  intro D _ ht
  obtain ⟨n,t,hv,hl⟩ := h _ D.2.1 D.2.2 (Interval.not_empty ht) _ _
    (evaluate_val D.2.1 D.2.2) ((read_ot _).mpr a.2.1) ht
  exact ⟨n,_,le_rfl,by rw [List.take_length,val_unique (evaluate_val (.exp _ D.2.1)
    (expand_ne_SRO D.2.1 _)) hv];exact hl⟩

theorem total_of_cof (h : EvalCof) : Total := fun a => (cover_of_cof h a).hit

#print axioms total_of_cof


theorem Hit.lower (h : Hit a D)
    (hs : ∀ b : exbOT.State, Term.val b.1 < Term.val a.1 → ∃ E, Hit b E) :
    Term.val a.1 ≤ rank D := by
  induction a using WellFounded.induction exbOT_wf.transGen generalizing D with
  | h a ih =>
    apply le_of_forall_lt
    intro α hα
    obtain ⟨b,hb⟩ := Common.terms.surjective ⟨α,hα.trans (Common.term_below a)⟩
    have he : Term.val b.1 = α := congrArg Subtype.val hb
    have hl := he.trans_lt hα
    obtain ⟨E,hE⟩ := hs b hl
    have ht := (source_reach a b).mpr ((read_lt _ _).mpr (Term.lt_of_val_lt_OT b.2.1 a.2.1 hl))
    rw [← he]
    exact (ih b ht hE (fun c hc => hs c (hc.trans hl))).trans_lt (BMRank.lt ((hE.reach h).mpr ht))

theorem Hit.upper (h : Hit a D)
    (hs : ∀ E, rank E < rank D → ∃ b, Hit b E) :
    rank D ≤ Term.val a.1 := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing a with
  | h D ih =>
    apply le_of_forall_lt
    intro α hα
    obtain ⟨E,he,_⟩ := Common.realizes D hα.le
    have hl := he.trans_lt hα
    obtain ⟨b,hb⟩ := hs E hl
    have ht := BMRank.rank_lt_iff.mp hl
    rw [← he]
    exact (ih E ht hb (fun C hc => hs C (hc.trans hl))).trans_lt
      (Term.val_lt_val b.2.1 a.2.1 ((read_lt _ _).mp ((source_reach _ _).mp ((hb.reach h).mp ht))))

theorem Hit.lower_of_cof (h : Hit a D) (hc : EvalCof) :
    Term.val a.1 ≤ Rewrite.rank (bmsAllL_wf 2) (embed D) :=
  (h.lower (fun b _ => total_of_cof hc b)).trans_eq (bm4_rank D)

theorem Hit.upper_of_descent (h : Hit a D) (hd : Desc3) :
    Rewrite.rank (bmsAllL_wf 2) (embed D) ≤ Term.val a.1 :=
  (bm4_rank D).symm.trans_le (h.upper (fun E _ => onto_iff.mpr hd E))

theorem lower_height (h : Total) : Common.ceiling ≤ Common.height := by
  rw [Common.ceiling_eq]
  exact Ordinal.iSup_le (fun n => Order.succ_le_iff.mpr
    (((marker n).lower (fun b _ => h b)).trans_lt (Common.below _)))

theorem upper_height (h : Onto) : Common.height ≤ Common.ceiling := by
  rw [Common.height_eq]
  exact Ordinal.iSup_le (fun n => Order.succ_le_iff.mpr
    (((marker n).upper (fun E _ => h E)).trans_lt (Common.term_below _)))

theorem lower_height_of_cof (h : EvalCof) : Ord.psi Lam 0 ≤
    Rewrite.rank (bmsAllL_wf 2) (asBms SRO) := lower_height (total_of_cof h)

theorem upper_height_of_descent (h : Desc3) :
    Rewrite.rank (bmsAllL_wf 2) (asBms SRO) ≤ Ord.psi Lam 0 := upper_height (onto_iff.mpr h)

#print axioms Hit.lower_of_cof
#print axioms Hit.upper_of_descent
#print axioms lower_height_of_cof
#print axioms upper_height_of_descent
end Ytosk.Inverse.Locate
