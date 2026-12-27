import Inverse.Epsilon

/-! # Computing the BMS exponent and logarithm without computing an ordinal

For every standard input M below SRO, power M is standard below SRO and
has rank omega ^ rank M. The inverse is defined on single-root matrices.
-/
namespace Ytosk.Inverse.Principal
open T Relation Forest Graft Limit
open BMRank (rank idx principal)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal Ordinal
open scoped Ordinal
variable {P A : BMRank.Single} {D E N : trio.State} {M Q : Mat} {n : Nat}

def standard (M : Mat) := Std M ∧ M ≠ SRO

theorem single (P : Mat) (hn : M ≠ []) :
    expand (graft P M) 1 = graft P (expand M 1) := by
  have := List.length_pos_iff.mpr hn
  rw [expand_one,expand_one,len,show P.length+M.length-1 = P.length+(M.length-1) by omega,
    Graft.take]

theorem compare (P : Mat) : TRIO.seqlex (graft P M) (graft P Q) ↔ TRIO.seqlex M Q := by
  rw [graft,graft,TRIO.seqlex_append_cancel]
  exact TRIO.seqlex_shiftr01 1 0

theorem earlier (P : Mat) (hn : N.1 ≠ []) (h : rank D < rank N) :
    ∃ i, rank D ≤ rank (trio.step N i) ∧ expand (graft P N.1) i = graft P (trio.step N i).1 := by
  by_cases hz : col N.1 (N.1.length-1) = (0,0,0)
  · exact ⟨1,Criterion.lex_le (Peel.at_zero (Peel.lex.mp h) hn hz),single P hn⟩
  rw [BMRank.eqn N hn,Ordinal.lt_iSup_iff] at h
  obtain ⟨i,hi⟩ := h
  exact ⟨i,Order.lt_succ_iff.mp hi,(Peel.move N hn hz).graft_step.2 i⟩

theorem down (P : Mat) (he : standard (graft P N.1)) (h : rank D ≤ rank N) :
    standard (graft P D.1) := by
  induction N using WellFounded.induction bm4_wf with
  | h N ih =>
    rcases h.eq_or_lt with hh|hh
    · rwa [Common.injective hh]
    have hn : N.1 ≠ [] := by intro hz; rw [BMRank.empty hz] at hh; exact not_lt_zero hh
    obtain ⟨i,hi,hg⟩ := earlier P hn hh
    apply ih (trio.step N i) ⟨hn,i,rfl⟩ _ hi
    rw [← hg]; exact ⟨.exp _ he.1,expand_ne_SRO he.1 _⟩

theorem strip (P : Mat) (hd : D.1 = graft P M) (he : E.1 = graft P N.1)
    (hr : rank D ≤ rank E) : standard M := by
  induction N using WellFounded.induction bm4_wf generalizing E with
  | h N ih =>
    rcases hr.eq_or_lt with hh|hh
    · have hq : M = N.1 := by
        rcases TRIO.seqlex_total M N.1 with h|h|h
        · exact h
        · exact (hh.not_lt (Peel.lex.mpr (by rw [hd,he,compare]; exact h))).elim
        · exact (hh.not_gt (Peel.lex.mpr (by rw [hd,he,compare]; exact h))).elim
      rw [hq]; exact N.2
    have hl := Peel.lex.mp hh
    rw [hd,he,compare] at hl
    have hn : N.1 ≠ [] := by intro hz; rw [hz] at hl; cases M <;> simp at hl
    by_cases hz : col N.1 (N.1.length-1) = (0,0,0)
    · have hi : (trio.step E 1).1 = graft P (trio.step N 1).1 := by
        change expand E.1 1 = _
        rw [he,single P hn]; rfl
      apply ih (trio.step N 1) ⟨hn,1,rfl⟩ hi
      apply Criterion.lex_le
      rw [hi,hd,compare]
      exact Peel.at_zero hl hn hz
    have hn' : E.1 ≠ [] := by intro hz; rw [BMRank.empty hz] at hh; exact not_lt_zero hh
    rw [BMRank.eqn E hn',Ordinal.lt_iSup_iff] at hh
    obtain ⟨i,hi⟩ := hh
    refine ih (trio.step N i) ⟨hn,i,rfl⟩ (E := trio.step E i) ?_ (Order.lt_succ_iff.mp hi)
    change expand E.1 i = _
    rw [he]; exact (Peel.move N hn hz).graft_step.2 i

theorem graft_std (h : N.1 = diag P.1.1) (hl : rank D < rank N) :
    standard (graft P.1.1 D.1) := by
  have ha : Atomic N.1 := by rw [h]; exact diag_atomic P.2
  rw [BMRank.eqn _ ha.1,Ordinal.lt_iSup_iff] at hl
  obtain ⟨n,hn⟩ := hl
  apply down P.1.1 (N := trio.step N n) _ (Order.lt_succ_iff.mp hn)
  have hi := (sInvX_std' N.2.1).resolve_left N.2.2
  have he : (trio.step N (n+1)).1 = graft P.1.1 (trio.step N n).1 := by
    change expand N.1 _ = graft _ (expand N.1 _)
    rw [h] at hi ⊢
    exact diag_step P.2 hi n
  rw [← he]; exact (trio.step N _).2

theorem graft_less (h : N.1 = diag P.1.1) (hd : D.1 = graft P.1.1 M) (hm : col M 0 = (0,0,0)) :
    rank D < rank N := by
  rw [Peel.lex,h,hd,diag,graft,TRIO.seqlex_append_cancel]
  cases M with
  | nil => simp
  | cons a M =>
    change a = (0,0,0) at hm
    subst a
    exact .inl (by simp [TRIO.collt,Lift.up])

theorem suffix_std (h : N.1 = diag P.1.1) (hd : D.1 = graft P.1.1 M) (hm : col M 0 = (0,0,0)) :
    standard M := by
  have ha : Atomic N.1 := by rw [h]; exact diag_atomic P.2
  have hl := graft_less h hd hm
  rw [BMRank.eqn _ ha.1,Ordinal.lt_iSup_iff] at hl
  obtain ⟨n,hn⟩ := hl
  have hi := (sInvX_std' N.2.1).resolve_left N.2.2
  refine strip _ hd (N := trio.step N n) (E := trio.step N (n+1)) ?_
    ((Order.lt_succ_iff.mp hn).trans (BMRank.le (expansion_reach _ (Nat.le_succ n))))
  change expand N.1 _ = graft _ (expand N.1 _)
  rw [h] at hi ⊢
  exact diag_step P.2 hi n


def keep (c : Nat × Nat × Nat) : Bool := decide (0 < c.1 ∧ c ≠ (1,0,0))
def anchor (M : Mat) := (0,0,0) :: M.tail.takeWhile keep
def lower (c : Nat × Nat × Nat) := (c.1-1,c.2)

def power (M : Mat) : Mat :=
  let p := anchor M
  if 2 ≤ p.length ∧ Search.lex M (p ++ [(1,0,0)]) then
    graft p (M.drop p.length)
  else graft p M

def logarithm (M : Mat) : Mat :=
  let p := anchor M
  let r := (M.drop p.length).map lower
  if 2 ≤ p.length ∧ Search.lex r (p ++ [(1,0,0)]) then p ++ r else r

theorem head (D : trio.State) : col D.1 0 = (0,0,0) := by
  by_cases hn : D.1 = []
  · rw [hn]; rfl
  have he := TRIO.stps_head ((std_stts D.2.1).resolve_left hn)
  generalize D.1 = L at he ⊢
  cases L <;> exact he

theorem clean (hf : Free P.1.1) (h : col M 0 = (0,0,0) ∨ col M 0 = (1,0,0)) :
    anchor (P.1.1 ++ M) = P.1.1 := by
  have hstop : M.takeWhile keep = [] := by
    cases M with
    | nil => rfl
    | cons c M =>
      change c = _ ∨ c = _ at h
      rcases h with rfl|rfl <;> rfl
  have ha := P.2
  have hz := head P.1
  generalize P.1.1 = L at ha hf hz ⊢
  cases L with
  | nil => exact (ha.1 rfl).elim
  | cons c L =>
    change c = _ at hz
    subst c
    have hh : ∀ i, i < L.length → keep (col L i) = true := by
      intro i hi
      apply decide_eq_true
      exact ⟨ha.2 (i+1) (by omega) (by simp [hi]),hf (i+1) (by simp [hi])⟩
    change _ :: (L ++ M).takeWhile keep = _
    congr 1
    clear ha hf
    induction L with
    | nil => exact hstop
    | cons a L ih =>
      have hk : keep a = true := hh 0 (by simp)
      rw [List.cons_append,List.takeWhile_cons,if_pos hk,ih (fun i hi =>
        hh (i+1) (by simp [hi]))]

theorem unfold_graft (hf : Free P.1.1) (h : A.1.1 = graft P.1.1 N.1) :
    anchor A.1.1 = P.1.1 ∧ (A.1.1.drop P.1.1.length).map lower = N.1 := by
  rw [h,graft]
  constructor
  · apply clean hf
    have he := head N
    generalize N.1 = L at he ⊢
    cases L with
    | nil => exact .inl rfl
    | cons c L => change c = _ at he; subst c; exact .inr rfl
  simp [Function.comp_def,Lift.up,lower]

theorem decompose (A : BMRank.Single) :
    ∃ (P : BMRank.Single) (N : trio.State), Free P.1.1 ∧ A.1.1 = graft P.1.1 N.1 := by
  classical
  by_cases hf : Free A.1.1
  · exact ⟨A,⟨[],Interval.standard (Interval.high_step 0)⟩,hf,by simp [graft]⟩
  simp only [Free,not_forall,not_not] at hf
  let i := Nat.find hf
  obtain ⟨hb,hc⟩ := Nat.find_spec hf
  have hi : i < A.1.1.length := hb
  have hp : 0 < i := by
    have he : col A.1.1 i = (1,0,0) := hc
    by_contra hh
    rw [show i = 0 by omega,head A.1] at he; simp at he
  have hm : ∀ j, j < i → col A.1.1 j ≠ (1,0,0) :=
    fun j hj hj' => Nat.find_min hf hj ⟨by omega,hj'⟩
  have ht : First A.1.1 i := ⟨hp,hi,hc,fun j hj hj' => ⟨A.2.2 j hj (by omega),hm j hj'⟩⟩
  let X : trio.State := ⟨diag (A.1.1.take i),ht.standard A.1.2.1⟩
  have he : (trio.step X 1).1 = A.1.1.take i := by
    change expand (diag (A.1.1.take i)) 1 = _
    rw [expand_one,diag_len,Nat.add_sub_cancel,diag,List.take_left]
  have ha : Atomic (trio.step X 1).1 := by
    rw [he]
    refine ⟨List.length_pos_iff.mp (by simp; omega),?_⟩
    intro j hj hj'
    rw [List.length_take] at hj'
    rw [entry_take _ _ (by omega : j < i)]
    exact A.2.2 j hj (by omega)
  let P : BMRank.Single := ⟨trio.step X 1,ha⟩
  have hP : P.1.1 = A.1.1.take i := he
  let R := (A.1.1.drop i).map lower
  have hr : A.1.1 = graft P.1.1 R := by
    rw [hP,graft]
    have hh : R.map Lift.up = A.1.1.drop i := by
      apply List.ext_getElem (by simp [R])
      intro j hj hj'
      have hl : i+j < A.1.1.length := by simp at hj'; omega
      have hh := A.2.2 (i+j) (by omega) hl
      change 0 < (col A.1.1 (i+j)).1 at hh
      simp [col,List.getD_eq_getElem?_getD,hl] at hh
      simp [R,Lift.up,lower, Nat.sub_add_cancel hh]
    rw [hh,List.take_append_drop]
  have hz : col R 0 = (0,0,0) := by
    have hci : A.1.1[i] = (1,0,0) := by
      simpa [col,List.getD_eq_getElem?_getD,hi] using ht.low
    simp [R,col,List.getD_eq_getElem?_getD,show 0 < A.1.1.length-i by omega,hci,lower]
  have hs := suffix_std (N := X) (P := P) (D := A.1) (congrArg diag hP.symm) hr hz
  refine ⟨P,⟨R,hs⟩,?_,hr⟩
  rw [hP]
  intro j hj
  rw [List.length_take] at hj
  rw [col_take _ (by omega : j < i)]; exact hm j (by omega)


theorem index_zero (h : ¬ 2 ≤ P.1.1.length) : idx P = 0 := by
  have hl := List.length_pos_iff.mpr P.2.1
  have he : rank P.1 ≤ 1 := by
    rw [BMRank.eqn _ P.2.1]
    apply Ordinal.iSup_le
    intro i
    rw [BMRank.empty (A := trio.step P.1 i) (expand_len_one (by omega : P.1.1.length = 1) i)]
    simp
  rw [principal P] at he
  by_contra hn
  exact he.not_gt (one_lt_opow.mpr ⟨one_lt_omega0,hn⟩)

theorem index_large (hf : Free P.1.1) (hl : 2 ≤ P.1.1.length) : idx P = rank P.1 :=
  (Epsilon.fixed_iff P).mp (Epsilon.free_fixed ⟨P.2,hf,hl⟩)

theorem absorbed (hf : Free P.1.1)
    (h : ¬ (2 ≤ P.1.1.length ∧ rank N < rank (BMRank.next P))) : idx P + rank N = rank N := by
  by_cases hl : 2 ≤ P.1.1.length
  · rw [index_large hf hl,add_eq_right_iff_mul_omega0_le,← BMRank.next_eq]
    exact le_of_not_gt fun he => h ⟨hl,he⟩
  rw [index_zero hl,zero_add]

theorem log_spec (A : BMRank.Single) :
    ∃ D : trio.State, D.1 = logarithm A.1.1 ∧ rank D = idx A := by
  obtain ⟨P,N,hf,he⟩ := decompose A
  obtain ⟨hp,hn⟩ := unfold_graft hf he
  have ht : Search.lex N.1 (P.1.1 ++ [(1,0,0)]) = true ↔ rank N < rank (BMRank.next P) :=
    by rw [Search.lex_iff,Peel.lex]; rfl
  simp only [logarithm,hp,hn,Epsilon.index_graft he]
  split
  · rename_i h
    have hs := (BMRank.prepend_iff P N).mpr (ht.mp h.2)
    let D : trio.State := ⟨_,hs⟩
    refine ⟨D,rfl,?_⟩
    rw [index_large hf h.1]
    exact BMRank.append (A := P.1) (B := N) (C := D) rfl
  rename_i h
  rw [ht] at h
  exact ⟨N,rfl,(absorbed hf h).symm⟩

theorem lifted (P : BMRank.Single) (h : N.1 = diag P.1.1) (hl : rank D < rank N) :
    ∃ A : BMRank.Single, A.1.1 = graft P.1.1 D.1 ∧ rank A.1 = ω ^ (idx P + rank D) := by
  let X : trio.State := ⟨_,graft_std h hl⟩
  exact ⟨⟨X,atomic P.2⟩,rfl,Epsilon.rank_graft (P := P) (D := X) (M := D) rfl⟩

theorem power_spec (D : trio.State) :
    ∃ A : BMRank.Single, A.1.1 = power D.1 ∧ rank A.1 = ω ^ rank D := by
  rcases family D.2.1 D.2.2 with he|⟨B,C,ha,he,_⟩
  · let X := Snoc.first 0
    have ha : Atomic X.1 := Forest.base 0
    have hi : idx ⟨X,ha⟩ = 0 := index_zero (by change ¬ 2 ≤ 1; decide)
    exact ⟨⟨X,ha⟩,by rw [he]; rfl,(principal ⟨X,ha⟩).trans
      (by rw [hi,BMRank.empty he])⟩
  obtain ⟨P,N,hf,hg⟩ := decompose ⟨B,ha⟩
  change B.1 = graft P.1.1 N.1 at hg
  let X : trio.State := ⟨_,Epsilon.diag_std P hf⟩
  have hx : X.1 = diag P.1.1 := rfl
  have hb : rank B < rank X := graft_less hx hg (head N)
  have hl := (BMRank.below_next he ha).trans_le (BMRank.jump_le
    (A := ⟨B,ha⟩) (B := ⟨X,diag_atomic P.2⟩) (BMRank.rank_lt_iff.mp hb))
  have hp : anchor D.1 = P.1.1 := by
    rw [he,hg,graft,List.append_assoc]
    apply clean hf
    have hh := head N
    generalize N.1 = L at hh ⊢
    cases L with
    | nil => exact .inl (head C)
    | cons c L => change c = _ at hh; subst c; exact .inr rfl
  have ht : Search.lex D.1 (P.1.1 ++ [(1,0,0)]) = true ↔ rank D < rank (BMRank.next P) :=
    by rw [Search.lex_iff,Peel.lex]; rfl
  simp only [power,hp]
  split
  · rename_i h
    have hd : rank B ≤ rank D := by rw [BMRank.append he]; exact le_self_add
    have hn : N.1 = [] := by
      by_contra hh
      have hh' : rank P.1 < rank B := by
        rw [Peel.lex,hg,graft]; exact TRIO.seqlex_prefix (by simp [hh]) _
      exact (ht.mp h.2).not_ge ((BMRank.jump_le (A := P) (B := ⟨B,ha⟩)
        (BMRank.rank_lt_iff.mp hh')).trans hd)
    rw [hn] at hg
    simp only [graft,List.map_nil,List.append_nil] at hg
    have hc : rank C ≤ rank D := by rw [BMRank.append he]; exact le_add_self
    have hr := BMRank.append he
    rw [show B = P.1 from Subtype.ext hg,← index_large hf h.1] at hr
    rw [he,hg,List.drop_left,hr]
    exact lifted P hx (hc.trans_lt hl)
  rename_i h
  rw [ht] at h
  simpa only [absorbed hf h] using lifted P hx hl


def powState (D : trio.State) : BMRank.Single :=
  ⟨⟨power D.1,by obtain ⟨A,he,_⟩ := power_spec D; rw [← he]; exact A.1.2⟩,
    by obtain ⟨A,he,_⟩ := power_spec D; change Atomic (power D.1); rw [← he]; exact A.2⟩

def logState (A : BMRank.Single) : trio.State :=
  ⟨logarithm A.1.1,by obtain ⟨D,he,_⟩ := log_spec A; rw [← he]; exact D.2⟩

theorem pow_rank (D : trio.State) : rank (powState D).1 = ω ^ rank D := by
  obtain ⟨A,he,hr⟩ := power_spec D
  rwa [show (powState D).1 = A.1 from Subtype.ext he.symm]

theorem log_rank (A : BMRank.Single) : rank (logState A) = idx A := by
  obtain ⟨D,he,hr⟩ := log_spec A
  rwa [show logState A = D from Subtype.ext he.symm]

theorem pow_log (A : BMRank.Single) : powState (logState A) = A := by
  apply Subtype.ext; apply Common.injective
  change rank (powState (logState A)).1 = _
  rw [pow_rank,log_rank,← principal]

theorem log_pow (D : trio.State) : logState (powState D) = D := by
  apply Common.injective
  apply (opow_right_inj one_lt_omega0).mp
  rw [log_rank,← principal,pow_rank]

def equiv : trio.State ≃ BMRank.Single := ⟨powState,logState,log_pow,pow_log⟩

theorem pow_lex (D E : trio.State) : TRIO.seqlex (power D.1) (power E.1) ↔ TRIO.seqlex D.1 E.1 := by
  change TRIO.seqlex (powState D).1.1 (powState E).1.1 ↔ _
  rw [← Peel.lex,← Peel.lex,pow_rank,pow_rank,opow_lt_opow_iff_right one_lt_omega0]

theorem pow_fixed (D : trio.State) : power D.1 = D.1 ↔ Fixed.Large D.1 := by
  rw [← Epsilon.iff_large, Epsilon.Fixed,← pow_rank]
  exact ⟨fun h => congrArg rank (show (powState D).1 = D from Subtype.ext h),
    fun h => congrArg Subtype.val (Common.injective h)⟩

theorem drop (A : BMRank.Single) (h : ¬ Fixed.Large A.1.1) :
    TransGen trio.Rel (logState A) A.1 := by
  rw [← BMRank.rank_lt_iff,log_rank]
  exact lt_of_le_of_ne (Epsilon.idx_bound A)
    (fun e => h ((Epsilon.iff_large _).mp ((Epsilon.fixed_iff A).mpr e)))

open Googology.Notation.ExBuchholz
open Term (exbOT)

def omegaState (a : exbOT.State) : exbOT.State :=
  ⟨writeTerm (omega (readTerm a.1)),
    (read_ot _).mp (by rw [read_write]; exact isOT_omega ((read_ot _).mpr a.2.1)),
    (read_lt _ _).mp (by
      rw [read_write]
      obtain ⟨b,hb⟩ := Logarithm.omega_shape ((read_ot _).mpr a.2.1) ((read_lt _ _).mpr a.2.2)
      rw [hb]; exact psi_lt_psi.mpr (.inl (by decide : T.z < one)))⟩

theorem omega_rank (a : exbOT.State) : Term.val (omegaState a).1 = ω ^ Term.val a.1 := by
  have h := Logarithm.value_omega ((read_ot _).mpr a.2.1) ((read_lt _ _).mpr a.2.2)
  unfold BMRank.value at h
  rwa [write_read] at h

theorem domain (a : exbOT.State) : Common.Domain (omegaState a) ↔ Common.Domain a := by
  unfold Common.Domain
  rw [omega_rank]
  refine ⟨fun h => (right_le_opow _ one_lt_omega0).trans_lt h,fun h => ?_⟩
  obtain ⟨D,he⟩ := (Common.range_iff _).mpr h
  rw [← he,← pow_rank]; exact Common.below _

theorem convert {a : exbOT.State} (ha : Common.Domain a) :
    Common.convert (omegaState a) = (powState (Common.convert a)).1 := by
  apply Common.injective
  rw [Common.rank_convert ((domain a).mpr ha),omega_rank,pow_rank,Common.rank_convert ha]

theorem correct_power (h : BMRank.Correct D) : BMRank.Correct (powState D).1 ↔
    evaluate (power D.1) = omega (evaluate D.1) := by
  have ho := isOT_omega h.1
  have he : rank (powState D).1 = BMRank.value (omega (evaluate D.1)) := by
    rw [pow_rank,h.2,Logarithm.value_omega h.1 (val_lt_Om1 (evaluate_val D.2.1 D.2.2))]
  refine ⟨fun hh => BMRank.value_inj hh.1 ho (hh.2.symm.trans he),fun hh => ?_⟩
  change isOT (evaluate (power D.1)) = true ∧ _ = BMRank.value (evaluate (power D.1))
  rw [hh]; exact ⟨ho,he⟩

#print axioms power_spec
#print axioms log_spec
#print axioms pow_fixed
#print axioms pow_lex
#print axioms convert
#print axioms correct_power
end Ytosk.Inverse.Principal
