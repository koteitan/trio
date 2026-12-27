import Inverse.WeakShift

/-! # It suffices to check epsilon indices divisible on the left by omega squared -/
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

def Square (A : trio.State) : Prop :=
  ∃ d : Ordinal.{0}, d ≠ 0 ∧ rank A = Ord.eps (ω * ω * d)

variable {d : Ordinal.{0}}

theorem limit_iff : Order.IsSuccLimit d ↔ d ≠ 0 ∧ ω ∣ d := by
  rw [Order.isSuccLimit_iff_of_orderBot,isSuccPrelimit_iff_omega0_dvd];rfl

theorem at_limit (he : rank A = Ord.eps (ω * Order.succ d))
    (hu : TRIO.seqlex Fan.summit.1 A.1) :
    ∃ B : trio.State, ∃ h : Fixed.Regular B.1, rank B = Ord.eps (ω * d) ∧
      TransGen trio.Rel B A ∧ A = jump B h := by
  have hω : StrictMono (fun x : Ordinal.{0} => ω * x) :=
    fun _ _ h => mul_lt_mul_of_pos_left h omega0_pos
  have hh : Ord.eps (ω * d) < rank A := (Ord.eps_strictMono (hω (Order.lt_succ d))).trans_eq he.symm
  obtain ⟨B,hb,_⟩ := Common.realizes A hh.le
  have hfan : rank Fan.summit ≤ rank B := by
    obtain ⟨c,hc⟩ := (limit_iff.mp (number_limit fan_regular)).2
    have hr : rank Fan.summit = Ord.eps (ω * c) := (number_rank (point fan_regular)).trans (congrArg _ hc)
    have hl : rank Fan.summit < rank A := Peel.lex.mpr hu
    rw [hr,he,Ord.eps_strictMono.lt_iff_lt] at hl
    rw [hr,hb]
    exact Ord.eps_strictMono.monotone (hω.monotone (Order.lt_succ_iff.mp (hω.lt_iff_lt.mp hl)))
  have hx : Fixed.Regular B.1 := by
    rcases hfan.eq_or_lt with h|h
    · rw [← Common.injective h];exact fan_regular
    have hn : ω * d ≠ 0 := by
      intro hz
      rw [hb,hz] at h
      exact (Ord.eps_strictMono.lt_iff_lt.mp
        ((number_rank (point fan_regular)).symm.trans_lt h)).not_ge zero_le
    exact (critical_iff.mpr ⟨Peel.lex.mp h,_,limit_iff.mpr ⟨hn,d,rfl⟩,hb⟩).1
  refine ⟨B,hx,hb,BMRank.rank_lt_iff.mp (hb.trans_lt hh),Common.injective ?_⟩
  have hn := Ord.eps_strictMono.injective ((number_rank (point hx)).symm.trans hb)
  rw [jump_rank,hn,he,Ordinal.mul_succ]

theorem of_successor (ih : Earlier A) (hu : TRIO.seqlex Fan.summit.1 A.1)
    (he : rank A = Ord.eps (ω * Order.succ d)) : Certified A.1 := by
  obtain ⟨B,h,_,hr,rfl⟩ := at_limit he hu
  exact summit_certified h (ih B hr)

theorem all_of_square (H : ∀ A, Earlier A → TRIO.seqlex Fan.summit.1 A.1 → Square A →
    Certified A.1) : ∀ A : trio.State, Certified A.1 := by
  apply all_of_critical
  intro A ih hc
  obtain ⟨hu,d,hl,he⟩ := critical_iff.mp hc
  obtain ⟨hn,c,rfl⟩ := limit_iff.mp hl
  by_cases h : Order.IsSuccPrelimit c
  · obtain ⟨d,rfl⟩ := isSuccPrelimit_iff_omega0_dvd.mp h
    exact H A ih hu ⟨d,fun hd => hn (by rw [hd,mul_zero,mul_zero]),by rw [mul_assoc];exact he⟩
  obtain ⟨d,_,rfl⟩ := Order.not_isSuccPrelimit_iff_succ_eq.mp h
  exact of_successor ih hu he

theorem square_critical (hu : TRIO.seqlex Fan.summit.1 A.1) (hh : Square A) : Critical A := by
  obtain ⟨d,hn,he⟩ := hh
  have h : ω * ω * d ≠ 0 := mul_ne_zero (mul_ne_zero omega0_pos.ne' omega0_pos.ne') hn
  exact critical_iff.mpr ⟨hu,_,limit_iff.mpr ⟨h,ω * d,(mul_assoc _ _ _)⟩,he⟩

theorem square_iff : Complete ↔ ∀ A, Earlier A → TRIO.seqlex Fan.summit.1 A.1 →
    Square A → Correct A := by
  refine ⟨fun h A _ _ _ => BMRank.complete_iff.mp h A,fun h => ?_⟩
  apply Forest.complete
  apply all_of_square
  intro A ih hu hh
  have hc := square_critical hu hh
  obtain ⟨ho,he⟩ := h A ih hu hh
  apply BMRank.certified_of_rank ih hc.1.atomic
  · rw [← atomic_root hc.1.atomic A.2.1 A.2.2];exact ho
  rw [← BMRank.principal,← atomic_root hc.1.atomic A.2.1 A.2.2]
  exact he

theorem square_bounds_iff : Complete ↔ ∀ A, Earlier A → TRIO.seqlex Fan.summit.1 A.1 →
    Square A → Remaining.At A.1 := by
  refine ⟨fun h A ih hu hh => bounds_iff.mp h A ih (square_critical hu hh),fun h => ?_⟩
  apply Forest.complete
  apply all_of_square
  intro A ih hu hh
  have hc := square_critical hu hh
  have hb := h A ih hu hh
  apply certify ih hc.1.atomic _ hb
  rw [← atomic_root hc.1.atomic A.2.1 A.2.2]
  exact hb.1

#print axioms at_limit
#print axioms all_of_square
#print axioms square_iff
#print axioms square_bounds_iff
end Ytosk.Inverse.Weak
