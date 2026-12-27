import Inverse.Logarithm

/-! # Epsilon numbers in the three-row order

All the rank computations below use the expansion relation alone.
-/
namespace Ytosk.Inverse.Epsilon
open Relation Forest Graft Limit
open BMRank (rank idx principal)
open Googology Ordinal
open scoped Ordinal
variable {P A : BMRank.Single} {D M N : trio.State}

theorem idx_lt : idx P < idx A ↔ rank P.1 < rank A.1 := by
  rw [principal P,principal A,opow_lt_opow_iff_right one_lt_omega0]

theorem idx_le : idx P ≤ idx A ↔ rank P.1 ≤ rank A.1 := by
  rw [← not_lt,idx_lt,not_lt]

theorem idx_bound (A : BMRank.Single) : idx A ≤ rank A.1 := by
  rw [principal A]; exact right_le_opow _ one_lt_omega0

/-- An atomic family of children computes the exponent by the same recursion. -/
theorem idx_children (A : BMRank.Single) (h : ∀ n, Atomic (trio.step A.1 n).1) :
    idx A = ⨆ n, Order.succ (idx ⟨trio.step A.1 n,h n⟩) := by
  apply le_antisymm
  · rw [BMRank.index_eq]
    apply Ordinal.iSup_le
    rintro ⟨B,hB⟩
    have hr := Peel.lex.mpr hB
    rw [BMRank.eqn A.1 A.2.1,Ordinal.lt_iSup_iff] at hr
    obtain ⟨n,hn⟩ := hr
    exact le_trans (Order.succ_le_succ (idx_le.mpr (Order.lt_succ_iff.mp hn)))
      (Ordinal.le_iSup (fun n => Order.succ (idx ⟨trio.step A.1 n,h n⟩)) n)
  apply Ordinal.iSup_le
  intro n
  exact Order.succ_le_of_lt (idx_lt.mpr (BMRank.decrease ⟨A.2.1,n,rfl⟩))

theorem last_zero (hn : M.1 ≠ []) (hz : col M.1 (M.1.length-1) = (0,0,0)) :
    rank M = Order.succ (rank (trio.step M 1)) := by
  apply le_antisymm _ (Order.succ_le_of_lt (BMRank.decrease ⟨hn,1,rfl⟩))
  rw [BMRank.eqn _ hn]
  apply Ordinal.iSup_le
  intro i
  rw [show trio.step M i = trio.step M 1 from Subtype.ext
    ((expand_zero_last hn hz i).trans (expand_zero_last hn hz 1).symm)]

theorem index_graft (h : A.1.1 = graft P.1.1 M.1) : idx A = idx P + rank M := by
  induction M using WellFounded.induction bm4_wf generalizing A with
  | h M ih =>
    by_cases hn : M.1 = []
    · rw [hn] at h
      simp [graft] at h
      rw [BMRank.empty hn,add_zero,show A = P from Subtype.ext (Subtype.ext h)]
    by_cases hz : col M.1 (M.1.length-1) = (0,0,0)
    · let B := trio.step A.1 1
      have hb : B.1 = graft P.1.1 (trio.step M 1).1 := by
        change expand A.1.1 1 = graft _ (expand _ 1)
        rw [h,expand_one,expand_one,len,show P.1.1.length+M.1.length-1 =
          P.1.1.length+(M.1.length-1) by have := List.length_pos_iff.mpr hn; omega,Graft.take]
      let Q : BMRank.Single := ⟨B,by rw [hb]; exact atomic P.2⟩
      have hQ : Q.1.1 = graft P.1.1 (trio.step M 1).1 := hb
      have he : A = ⟨BMRank.next Q,Snoc.atomic_snoc Q.2⟩ := by
        apply Subtype.ext; apply Subtype.ext
        change A.1.1 = Q.1.1 ++ [(1,0,0)]
        rw [h,hQ]
        have hl := List.length_pos_iff.mpr hn
        have hc : M.1[M.1.length-1] = (0,0,0) := by
          simpa [col,List.getD_eq_getElem?_getD,show M.1.length-1 < M.1.length by omega] using hz
        have hg : (trio.step M 1).1 ++ [(0,0,0)] = M.1 := by
          change expand M.1 1 ++ _ = _
          rw [expand_one,← hc,List.take_append_getElem,show M.1.length-1+1 = M.1.length by omega,
            List.take_length]
        conv_lhs => rw [← hg]
        simp [graft,Lift.up]
      rw [he,BMRank.next_index,ih (trio.step M 1) ⟨hn,1,rfl⟩ hQ,last_zero hn hz,
        Order.succ_eq_add_one,Order.succ_eq_add_one,add_assoc]
    have hi := (sInvX_std' M.2.1).resolve_left M.2.2
    obtain ⟨_,_,_,_,_,he⟩ := expansion_data P.2 hi hn hz
    have hh (n : Nat) : (trio.step A.1 n).1 = graft P.1.1 (trio.step M n).1 := by
      change expand A.1.1 n = _
      rw [h]; exact he n
    have ha (n : Nat) : Atomic (trio.step A.1 n).1 := by rw [hh]; exact atomic P.2
    rw [idx_children A ha,BMRank.eqn M hn,Ordinal.add_iSup]
    apply iSup_congr
    intro n
    rw [ih (trio.step M n) ⟨hn,n,rfl⟩ (A := ⟨trio.step A.1 n,ha n⟩) (hh n),
      Order.succ_eq_add_one,Order.succ_eq_add_one,add_assoc]

theorem rank_graft (h : D.1 = graft P.1.1 M.1) : rank D = ω ^ (idx P + rank M) := by
  let Q : BMRank.Single := ⟨D,by rw [h]; exact atomic P.2⟩
  exact (principal Q).trans (congrArg (fun a : Ordinal.{0} => ω ^ a) (index_graft (A := Q) h))


def Fixed (d : Ordinal.{0}) : Prop := ω ^ d = d

theorem fixed_iff (A : BMRank.Single) : Fixed (rank A.1) ↔ idx A = rank A.1 := by
  unfold Fixed
  conv_lhs => rhs; rw [principal A]
  rw [opow_right_inj one_lt_omega0,eq_comm]

theorem diag_rank (he : D.1 = diag P.1.1) (n : Nat) :
    rank (trio.step D (n+1)) = ω ^ (idx P + rank (trio.step D n)) := by
  have hi := (sInvX_std' D.2.1).resolve_left D.2.2
  apply rank_graft
  change expand D.1 (n+1) = graft _ (expand _ n)
  rw [he] at hi ⊢
  exact diag_step P.2 hi n

theorem criterion (A : BMRank.Single)
    (h : ∀ n, ∃ B : BMRank.Single, rank B.1 < rank A.1 ∧ rank (trio.step A.1 n) ≤ idx B) :
    Fixed (rank A.1) := by
  rw [fixed_iff]
  apply le_antisymm (idx_bound A)
  rw [BMRank.eqn _ A.2.1]
  apply Ordinal.iSup_le
  intro n
  obtain ⟨B,hl,hb⟩ := h n
  exact Order.succ_le_of_lt (hb.trans_lt (idx_lt.mpr hl))

theorem diag_fixed (he : D.1 = diag P.1.1) : Fixed (rank D) := by
  have ha : Atomic D.1 := by rw [he]; exact diag_atomic P.2
  apply criterion ⟨D,ha⟩
  intro n
  have hr := diag_rank he n
  have hb := (BMRank.atomic_iff _).mpr ⟨_,hr⟩
  let B : BMRank.Single := ⟨trio.step D (n+1),hb⟩
  have hi : idx B = idx P + rank (trio.step D n) :=
    (opow_right_inj one_lt_omega0).mp ((principal B).symm.trans hr)
  exact ⟨B,BMRank.decrease ⟨ha.1,n+1,rfl⟩,hi.symm ▸ le_add_self⟩

theorem least (he : D.1 = diag P.1.1) {d : Ordinal.{0}} (hd : Fixed d) (hl : idx P < d) :
    rank D ≤ d := by
  have ha : Atomic D.1 := by rw [he]; exact diag_atomic P.2
  rw [BMRank.eqn D ha.1]
  apply Ordinal.iSup_le
  intro n
  apply Order.succ_le_of_lt
  induction n with
  | zero =>
    have hx : (trio.step D 0).1 = [] := by
      have hi := (sInvX_std' D.2.1).resolve_left D.2.2
      change expand D.1 0 = []
      rw [he] at hi ⊢
      rw [diag_expand P.2 hi]; rfl
    rw [BMRank.empty hx]; exact zero_le.trans_lt hl
  | succ n ih =>
    rw [diag_rank he]
    have hp : IsPrincipal (· + ·) d := hd ▸ isPrincipal_add_omega0_opow d
    exact ((opow_lt_opow_iff_right one_lt_omega0).mpr (hp hl ih)).trans_eq hd

theorem free_fixed (h : Ytosk.Inverse.Fixed.Large D.1) : Fixed (rank D) := by
  induction D using WellFounded.induction bm4_wf with
  | h D ih =>
    by_cases hz : col D.1 (D.1.length-1) = (1,1,0)
    · let N := trio.step D 1
      have hn : N.1 = D.1.take (D.1.length-1) := expand_one D.1
      let Q : BMRank.Single := ⟨N,by rw [hn]; exact h.atomic.take h.length⟩
      apply diag_fixed (P := Q)
      have hl := h.length
      have he : D.1[D.1.length-1] = (1,1,0) := by
        simpa [col,List.getD_eq_getElem?_getD,show D.1.length-1 < D.1.length by omega] using hz
      change D.1 = diag N.1
      rw [hn,diag,← he,List.take_append_getElem,show D.1.length-1+1 = D.1.length by omega,List.take_length]
    have hr : Ytosk.Inverse.Fixed.Regular D.1 := ⟨h,hz⟩
    apply criterion ⟨D,h.atomic⟩
    intro n
    have ha := hr.child ((sInvX_std' D.2.1).resolve_left D.2.2) (by omega : 2 ≤ n+2)
    have he : trio.Rel (trio.step D (n+2)) D := ⟨h.atomic.1,_,rfl⟩
    let B : BMRank.Single := ⟨trio.step D (n+2),ha.atomic⟩
    refine ⟨B,BMRank.decrease he,?_⟩
    rw [(fixed_iff B).mp (ih _ he ha)]
    exact BMRank.le (expansion_reach D (by omega : n ≤ n+2))


theorem gap (ha : Atomic D.1) (hn : ¬ Free D.1) :
    ∃ P : BMRank.Single, ∃ N : trio.State, Free P.1.1 ∧ N.1 = diag P.1.1 ∧
      rank P.1 < rank D ∧ rank D < rank N := by
  classical
  simp only [Free,not_forall,not_not] at hn
  let i := Nat.find hn
  obtain ⟨hb,hc⟩ := Nat.find_spec hn
  have hp : 0 < i := by
    have he : entry D.1 0 i = 1 := e0_of_col hc
    have hz := ((sInvX_std' D.2.1).resolve_left D.2.2).e00
    by_contra hh
    rw [show i = 0 by omega,hz] at he; contradiction
  have hi : i < D.1.length := hb
  have hm : ∀ j, j < i → col D.1 j ≠ (1,0,0) :=
    fun j hj hj' => Nat.find_min hn hj ⟨by omega,hj'⟩
  have hf : First D.1 i := ⟨hp,hi,hc,fun j hj hj' => ⟨ha.2 j hj (by omega),hm j hj'⟩⟩
  let N : trio.State := ⟨diag (D.1.take i),hf.standard D.2.1⟩
  have he : (trio.step N 1).1 = D.1.take i := by
    change expand (diag (D.1.take i)) 1 = _
    rw [expand_one,diag_len,Nat.add_sub_cancel,diag,List.take_left]
  have ht : Atomic (trio.step N 1).1 := by
    rw [he]
    refine ⟨List.length_pos_iff.mp (by simp; omega),?_⟩
    intro j hj hj'
    rw [List.length_take] at hj'
    rw [entry_take _ _ (by omega : j < i)]
    exact ha.2 j hj (by omega)
  refine ⟨⟨trio.step N 1,ht⟩,N,?_,?_,?_,?_⟩
  · change Free (trio.step N 1).1
    rw [he]
    intro j hj
    rw [List.length_take] at hj
    rw [col_take _ (by omega : j < i)]
    exact hm j (by omega)
  · exact congrArg diag he.symm
  · apply BMRank.lt
    apply Snoc.strict_prefix ht.1
    · exact ⟨D.1.drop i,by rw [he,List.take_append_drop]⟩
    rw [he,List.length_take]; omega
  rw [Peel.lex]
  have hh : D.1 = D.1.take i ++ (1,0,0) :: D.1.drop (i+1) := by
    have hci : D.1[i] = (1,0,0) := by
      simpa [col,List.getD_eq_getElem?_getD,hi] using hf.low
    rw [← hci,← List.singleton_append,← List.append_assoc,List.take_append_getElem,List.take_append_drop]
  conv_lhs => rw [hh]
  exact before_diag _ _

theorem iff_large (D : trio.State) :
    Fixed (rank D) ↔ Ytosk.Inverse.Fixed.Large D.1 := by
  refine ⟨fun h => ?_,free_fixed⟩
  have ha := (BMRank.atomic_iff D).mpr ⟨rank D,h.symm⟩
  have hf : Free D.1 := by
    by_contra hn
    obtain ⟨P,N,_,he,hl,hu⟩ := gap ha hn
    exact hu.not_ge (least he h ((idx_bound P).trans_lt hl))
  refine ⟨ha,hf,?_⟩
  by_contra! hl
  have hn := List.length_pos_iff.mpr ha.1
  have h1 : rank D ≤ 1 := by
    rw [BMRank.eqn D ha.1]
    apply Ordinal.iSup_le
    intro n
    rw [BMRank.empty (A := trio.step D n) (expand_len_one (by omega : D.1.length = 1) n)]
    simp
  have hh := (one_lt_opow.mpr ⟨one_lt_omega0,(BMRank.pos ha.1).ne'⟩)
  exact (hh.trans_eq h).not_ge h1

theorem diag_std (P : BMRank.Single) (hf : Free P.1.1) :
    Std (diag P.1.1) ∧ diag P.1.1 ≠ SRO := by
  let N := BMRank.next P
  have hi : First N.1 P.1.1.length := by
    refine ⟨List.length_pos_iff.mpr P.2.1,by simp [N,BMRank.next],
      Blocks.col_right P.1.1 [(1,0,0)] 0,?_⟩
    intro j hp hj
    rw [← col_take _ hj,← entry_take _ _ hj]
    change 0 < entry ((P.1.1 ++ [(1,0,0)]).take P.1.1.length) 0 j ∧
      col ((P.1.1 ++ [(1,0,0)]).take P.1.1.length) j ≠ _
    rw [List.take_left]; exact ⟨P.2.2 _ hp hj,hf _ hj⟩
  have he := hi.standard N.2.1
  have hh : N.1.take P.1.1.length = P.1.1 := List.take_left
  rwa [hh] at he


open Googology.Notation.ExBuchholz

/-- The ordinal index among the epsilon numbers. -/
abbrev Points := {D : trio.State // Ytosk.Inverse.Fixed.Large D.1}

def earlier (X Y : Points) := TransGen trio.Rel X.1 Y.1
instance wf : IsWellFounded Points earlier := ⟨InvImage.wf Subtype.val bm4_wf.transGen⟩
noncomputable def number (X : Points) := IsWellFounded.rank earlier X

theorem number_eq (X : Points) : number X =
    ⨆ Y : {Y : Points // TRIO.seqlex Y.1.1 X.1.1}, Order.succ (number Y.1) := by
  rw [number,IsWellFounded.rank_eq]
  apply le_antisymm
  · apply Ordinal.iSup_le
    rintro ⟨Y,h⟩
    exact Ordinal.le_iSup (fun Y : {Y : Points // TRIO.seqlex Y.1.1 X.1.1} =>
      Order.succ (number Y.1)) ⟨Y,Peel.lex.mp (BMRank.lt h)⟩
  apply Ordinal.iSup_le
  rintro ⟨Y,h⟩
  exact Ordinal.le_iSup (fun Y : {Y : Points // earlier Y X} =>
    Order.succ (number Y.1)) ⟨Y,BMRank.rank_lt_iff.mp (Peel.lex.mpr h)⟩

theorem number_rank (X : Points) : rank X.1 = Ord.eps (number X) := by
  induction X using WellFounded.induction (show WellFounded earlier from wf.wf) with
  | h X ih =>
    obtain ⟨d,hd⟩ := (mem_range_deriv (isNormal_opow one_lt_omega0)).mpr (free_fixed X.2)
    change Ord.eps d = rank X.1 at hd
    have hle : number X ≤ d := by
      rw [number,IsWellFounded.rank_eq]
      apply Ordinal.iSup_le
      rintro ⟨Y,hy⟩
      exact Order.succ_le_of_lt (Ord.eps_strictMono.lt_iff_lt.mp
        (show Ord.eps (number Y) < Ord.eps d by rw [← ih _ hy,hd]; exact BMRank.lt hy))
    rcases hle.eq_or_lt with he|hl
    · rw [he,hd]
    have hh := (Ord.eps_strictMono hl).trans_eq hd
    obtain ⟨C,hc,_⟩ := Common.realizes X.1 hh.le
    have hf : Fixed (rank C) := by rw [hc]; exact Ord.opow_eps _
    let Y : Points := ⟨C,(iff_large _).mp hf⟩
    have hy : earlier Y X := BMRank.rank_lt_iff.mp (hc.trans_lt hh)
    have hn : number Y < number X := IsWellFounded.rank_lt_of_rel (r := earlier) hy
    exact ((Ord.eps_strictMono hn).ne ((ih _ hy).symm.trans hc)).elim

theorem number_step (X Y : Points) (he : Y.1.1 = diag X.1.1) :
    number Y = Order.succ (number X) := by
  let P : BMRank.Single := ⟨X.1,X.2.atomic⟩
  have hp := (fixed_iff P).mp (free_fixed X.2)
  have hlt : rank X.1 < rank Y.1 := Peel.lex.mpr (by
    rw [he]; exact TRIO.seqlex_prefix (by simp : [(1,1,0)] ≠ []) _)
  rw [number_rank,number_rank] at hlt
  refine le_antisymm ?_ (Order.succ_le_of_lt (Ord.eps_strictMono.lt_iff_lt.mp hlt))
  apply Ord.eps_strictMono.le_iff_le.mp
  rw [← number_rank]
  apply least (P := P) he (Ord.opow_eps _)
  rw [hp]
  exact (number_rank X).trans_lt (Ord.eps_strictMono (Order.lt_succ _))

#print axioms index_graft
#print axioms rank_graft
#print axioms iff_large
#print axioms number_rank
#print axioms number_step
end Ytosk.Inverse.Epsilon
