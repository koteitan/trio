import Inverse.WeakBoundary

/-! # Computing the epsilon index of a (110) block from the rank of its contents -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

open Low (limit lastArg ceiling part)
open BMRank (rank Correct)
variable {A B D : trio.State}

namespace Cap
open Copies (Prefix)
variable {R N : Mat}

open Googology Googology.Notation.ExBuchholz Ordinal
open Epsilon (Points number number_rank)
open Low (put series)
open scoped Ordinal
variable {X Y : Points} {α β : Ordinal.{0}}

theorem put_large (hp : Fixed.Large P) (M : Mat) : Fixed.Large (put P M) := by
  have hl := Low.len P M
  have := hp.length
  refine ⟨Low.atomic hp.atomic,?_,by omega⟩
  intro i hi
  rcases lt_trichotomy i P.length with h|rfl|h
  · rw [← col_take _ h,Low.form,List.take_left];exact hp.free _ h
  · rw [Low.start];decide
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  intro hc
  have he := e0_of_col hc
  rw [Low.row _ (by omega)] at he;omega

theorem series_large (hp : Fixed.Large P) (M : Mat) (n : Nat) : Fixed.Large (series P M n) := by
  induction n with
  | zero => simpa [series]
  | succ n ih => rw [Low.series_succ];exact put_large ih _

theorem index_sup (Y : Points) (f : Nat → Points)
    (he : ∀ n, (f n).1 = trio.step Y.1 n)
    (hm : ∀ n, number (f n) < number (f (n+1))) :
    number Y = ⨆ n, number (f n) := by
  apply le_antisymm
  · rw [Epsilon.number_eq]
    apply Ordinal.iSup_le
    rintro ⟨X,hX⟩
    have hr : rank X.1 < rank Y.1 := Peel.lex.mpr hX
    rw [BMRank.eqn _ Y.2.atomic.1,Ordinal.lt_iSup_iff] at hr
    obtain ⟨n,hn⟩ := hr
    have hl := Order.lt_succ_iff.mp hn
    rw [← he] at hl
    have ht := number_lt.mp (hm n)
    exact (Order.succ_le_of_lt (number_lt.mpr (hl.trans_lt ht) : number X < number (f (n+1)))).trans
      (Ordinal.le_iSup (fun n => number (f n)) (n+1))
  apply Ordinal.iSup_le
  intro n
  apply le_of_lt
  apply number_lt.mpr
  rw [he];exact BMRank.decrease ⟨Y.2.atomic.1,n,rfl⟩

theorem rank_sup (hn : D.1 ≠ []) (hz : col D.1 (D.1.length-1) ≠ (0,0,0)) :
    rank D = ⨆ n, rank (trio.step D n) := by
  apply le_antisymm
  · rw [BMRank.eqn _ hn]
    apply Ordinal.iSup_le
    intro n
    exact (Order.succ_le_of_lt (Groups.strict_steps hn hz n)).trans
      (Ordinal.le_iSup (fun n => rank (trio.step D n)) (n+1))
  exact Ordinal.iSup_le fun n => (BMRank.decrease ⟨hn,n,rfl⟩).le

theorem index_put (D : trio.State) (he : Y.1.1 = put X.1.1 D.1) :
    number Y = number X + ω ^ rank D := by
  induction D using WellFounded.induction bm4_wf generalizing X Y with
  | h D ih =>
    by_cases hn : D.1 = []
    · rw [BMRank.empty hn,opow_zero,← Order.succ_eq_add_one]
      apply Epsilon.number_step
      rw [he,hn,Low.form,Low.block,TRIO.shiftr01,diag];rfl
    by_cases hz : col D.1 (D.1.length-1) = (0,0,0)
    · let E := trio.step D 1
      have he' (n : Nat) : (trio.step Y.1 n).1 = series X.1.1 E.1 n := by
        change expand Y.1.1 n = _
        rw [he,Low.duplicate _ hn hz];rfl
      let f (n : Nat) : Points := ⟨trio.step Y.1 n,by rw [he'];exact series_large X.2 _ _⟩
      have hf (n : Nat) : number (f n) = number X + ω ^ rank E * n := by
        induction n with
        | zero =>
          have hx : f 0 = X := Subtype.ext (Subtype.ext ((he' 0).trans (by simp [series])))
          rw [hx,Nat.cast_zero,mul_zero,add_zero]
        | succ n ind =>
          have hh : (f (n+1)).1.1 = put (f n).1.1 E.1 := by
            change (trio.step Y.1 (n+1)).1 = put (trio.step Y.1 n).1 E.1
            rw [he',he',Low.series_succ]
          rw [ih E ⟨hn,1,rfl⟩ hh,ind,Nat.cast_succ,mul_add,mul_one,add_assoc]
      have hm (n : Nat) : number (f n) < number (f (n+1)) := by
        rw [hf,hf]
        exact add_lt_add_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (by omega))
          (opow_pos _ omega0_pos)) _
      rw [index_sup Y f (fun _ => rfl) hm,Epsilon.last_zero hn hz,opow_succ]
      conv_rhs => arg 2;arg 2;rw [← iSup_natCast]
      rw [Ordinal.mul_iSup,Ordinal.add_iSup]
      exact congrArg iSup (funext hf)
    have he' (n : Nat) : (trio.step Y.1 n).1 = put X.1.1 (trio.step D n).1 := by
      change expand Y.1.1 n = _
      rw [he,Low.move _ (Peel.move D hn hz)];rfl
    let f (n : Nat) : Points := ⟨trio.step Y.1 n,by rw [he'];exact put_large X.2 _⟩
    have hf (n : Nat) : number (f n) = number X + ω ^ rank (trio.step D n) :=
      ih (trio.step D n) ⟨hn,n,rfl⟩ (Y := f n) (he' n)
    have hm (n : Nat) : number (f n) < number (f (n+1)) := by
      rw [hf,hf]
      exact add_lt_add_right ((opow_lt_opow_iff_right one_lt_omega0).mpr (Groups.strict_steps hn hz n)) _
    rw [index_sup Y f (fun _ => rfl) hm,rank_sup hn hz,
      (isNormal_opow one_lt_omega0).map_iSup,Ordinal.add_iSup]
    · exact congrArg iSup (funext hf)
    exact ⟨rank D,by rintro _ ⟨n,rfl⟩;exact (BMRank.decrease ⟨hn,n,rfl⟩).le⟩

#print axioms index_put
end Cap
end Ytosk.Inverse.Weak
