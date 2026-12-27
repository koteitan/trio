import Inverse.WeakSquare

/-! # The epsilon index of a finite block and its repetitions -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

open Googology Googology.Notation.ExBuchholz
open Epsilon (Points number number_rank)
open BMRank (rank Correct)
open Ordinal
open scoped Ordinal
variable {A B : trio.State} {X Y : Points}

open Powers (block put series)
open Witness (highM)
namespace Finite
variable {k m : Nat} {α β γ : Ordinal.{0}}

theorem block_ok (k : Nat) : Copies.Block (block k) := by
  refine ⟨by simp [block],rfl,?_⟩
  intro j hj hl
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hi : i < k := by simpa [block] using hl
  have he : col (block k) (i+1) = (2,0,0) := by
    simp [block,col,List.getD_eq_getElem?_getD,hi]
  rw [e0_of_col he]

theorem put_large (hp : Fixed.Large P) (k : Nat) : Fixed.Large (put P k) := by
  have hl := Powers.length P k
  have h1 := hp.length
  refine ⟨Powers.atomic hp.atomic,?_,by omega⟩
  intro i hi
  rcases lt_trichotomy i P.length with h|rfl|h
  · rw [← col_take _ h,Powers.put,List.take_left]
    exact hp.free _ h
  · rw [Powers.start];decide
  rw [Powers.leaf h hi];decide

theorem put_regular (hp : Fixed.Large P) (k : Nat) : Fixed.Regular (put P (k+1)) := by
  refine ⟨put_large hp _,?_⟩
  have := Powers.length P (k+1)
  rw [Powers.leaf (by omega : P.length < (put P (k+1)).length-1) (by omega)]
  decide

theorem series_large (hp : Fixed.Large P) (k n : Nat) : Fixed.Large (series P k n) := by
  induction n with
  | zero => simpa [series]
  | succ n ih => rw [Powers.series_succ];exact put_large ih _

def placed (X : Points) (k : Nat) (hs : standard (put X.1.1 k)) : Points :=
  ⟨⟨_,hs⟩,put_large X.2 k⟩

def repeatAt (X : Points) (k n : Nat) (hs : standard (series X.1.1 k n)) : Points :=
  ⟨⟨_,hs⟩,series_large X.2 k n⟩

theorem series_std (hs : standard (put P (k+1))) (n : Nat) : standard (series P k n) := by
  rw [← Powers.expand_put]
  exact ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩

noncomputable def unit (k : Nat) : Ordinal.{0} := ω ^ (k : Ordinal.{0})

theorem unit_pos (k : Nat) : 0 < unit k := opow_pos _ omega0_pos

theorem unit_succ (k : Nat) : unit (k+1) = unit k * ω := by
  rw [unit,Nat.cast_succ,← Order.succ_eq_add_one,opow_succ];rfl

theorem unit_mono : StrictMono unit := fun _ _ h =>
  (opow_lt_opow_iff_right one_lt_omega0).mpr (Nat.cast_lt.mpr h)

theorem series_number (ih : ∀ (X : Points) (hs : standard (put X.1.1 k)),
    number (placed X k hs) = number X + unit k)
    (X : Points) (h : ∀ n, standard (series X.1.1 k n)) (n : Nat) :
    number (repeatAt X k n (h n)) = number X + unit k * n := by
  induction n with
  | zero =>
    have he : repeatAt X k 0 (h 0) = X := Subtype.ext (Subtype.ext (by
      change series X.1.1 k 0 = _;simp [series]))
    rw [he,Nat.cast_zero,mul_zero,add_zero]
  | succ n ind =>
    have hs : standard (put (repeatAt X k n (h n)).1.1 k) := by
      change standard (put (series X.1.1 k n) k)
      rw [← Powers.series_succ];exact h _
    have he : repeatAt X k (n+1) (h (n+1)) = placed (repeatAt X k n (h n)) k hs :=
      Subtype.ext (Subtype.ext (Powers.series_succ _ _ _))
    rw [he,ih,ind,Nat.cast_succ,mul_add,mul_one,add_assoc]

theorem put_number (k : Nat) (X : Points) (hs : standard (put X.1.1 k)) :
    number (placed X k hs) = number X + unit k := by
  induction k generalizing X with
  | zero =>
    have he : (placed X 0 hs).1.1 = diag X.1.1 := rfl
    rw [Epsilon.number_step X _ he,unit,Nat.cast_zero,opow_zero,Order.succ_eq_add_one]
  | succ k ih =>
    let Y := placed X (k+1) hs
    have hy : Fixed.Regular Y.1.1 := put_regular X.2 k
    have hn (n : Nat) := series_number ih X (series_std hs) n
    have he (n : Nat) : (repeatAt X k n (series_std hs n)).1 = trio.step Y.1 n :=
      Subtype.ext (Powers.expand_put _ _ _).symm
    rw [unit_succ]
    apply le_antisymm
    · change number (point hy) ≤ _
      rw [number_sup hy]
      apply Ordinal.iSup_le
      intro n
      have he' : branch hy n = repeatAt X k (n+2) (series_std hs (n+2)) :=
        Subtype.ext (he _).symm
      rw [he',hn]
      exact (add_lt_add_right (mul_lt_mul_of_pos_left (natCast_lt_omega0 _) (unit_pos k)) _).le
    rw [← iSup_natCast,Ordinal.mul_iSup,Ordinal.add_iSup]
    apply Ordinal.iSup_le
    intro n
    rw [← hn]
    apply le_of_lt
    apply number_lt.mpr
    rw [he]
    exact BMRank.decrease ⟨hy.atomic.1,n,rfl⟩

theorem index_eq (he : Y.1.1 = put X.1.1 k) : number Y = number X + unit k := by
  have hs : standard (put X.1.1 k) := he ▸ Y.1.2
  rw [show Y = placed X k hs from Subtype.ext (Subtype.ext he)]
  exact put_number _ _ _


theorem not_dvd_add (h : m < k) (α : Ordinal.{0}) : ¬ unit k ∣ α + unit m := by
  intro hd
  have hh := mod_lt α (unit_pos k).ne'
  have hs : α % unit k + unit m < unit k :=
    isPrincipal_add_omega0_opow _ hh (unit_mono h)
  have he := mod_eq_zero_of_dvd hd
  rw [← div_add_mod α (unit k),add_assoc,mul_add_mod_self,mod_eq_of_lt hs] at he
  exact (unit_pos m).ne' (Ordinal.add_eq_zero_iff.mp he).2

theorem lower (hh : rank highM ≤ rank X.1) (he : X.1.1 = put P k) :
    ∃ Y : Points, Y.1.1 = P := by
  have hs : standard P := by
    have hs := Sibling.take (i := P.length) X.1.2
    rw [he,Powers.put,List.take_left] at hs
    exact hs
  let A : trio.State := ⟨P,hs⟩
  have hl : 2 ≤ P.length := by
    by_contra! hn
    apply hh.not_gt
    apply Peel.lex.mpr
    have h0 := Principal.head X.1
    rw [he,Powers.put] at h0 ⊢
    cases P with
    | nil => exact (by decide : (1,1,0) ≠ (0,0,0)) h0 |>.elim
    | cons c P =>
      change c = (0,0,0) at h0
      subst c
      cases P with
      | nil =>
        change TRIO.seqlex ((0,0,0)::(1,1,0)::_) [(0,0,0),(1,1,1)]
        exact .inr ⟨rfl,.inl (by simp [TRIO.collt])⟩
      | cons => simp at hn
  have hp := X.2
  rw [he,Powers.put] at hp
  refine ⟨⟨A,⟨List.length_pos_iff.mp (by omega : 0 < P.length),?_⟩,?_,hl⟩,rfl⟩
  · intro i hi hi'
    change 0 < entry P 0 i
    have hh := hp.atomic.2 i hi (by rw [List.length_append];change i < P.length at hi';omega)
    rw [← entry_take _ _ (show i < P.length from hi'),List.take_left] at hh
    exact hh
  intro i hi
  have hh := hp.free i (by rw [List.length_append];change i < P.length at hi;omega)
  rw [← col_take _ (show i < P.length from hi),List.take_left] at hh
  exact hh

theorem put_standard (hh : rank highM ≤ rank X.1) (hd : unit k ∣ number X) :
    standard (put X.1.1 k) := by
  induction k with
  | zero => exact Epsilon.diag_std ⟨X.1,X.2.atomic⟩ X.2.free
  | succ k ih =>
    have hd' : unit k ∣ number X :=
      dvd_trans (opow_dvd_opow _ (Nat.cast_le.mpr (Nat.le_succ k))) hd
    have he : put X.1.1 (k+1) = put X.1.1 k ++ [(2,0,0)] := by
      rw [Powers.put,Powers.put,Powers.block,Powers.block,List.replicate_succ',List.append_assoc]
      rfl
    rw [he]
    apply Copies.grow X.2 (block_ok k) (ih hd')
    rintro ⟨Q,hq⟩
    obtain ⟨Y,hy⟩ := lower (k := k) hh hq
    have hn : X.1.1 = put Y.1.1 k := by rw [hy];exact hq
    rw [index_eq hn] at hd
    exact not_dvd_add (Nat.lt_succ_self _) _ hd

#print axioms put_number
#print axioms put_standard
end Finite
end Ytosk.Inverse.Weak
