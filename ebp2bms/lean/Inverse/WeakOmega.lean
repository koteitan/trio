import Inverse.WeakFiniteTail

/-! # Exact reduction to multiples of omega to the omega -/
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

theorem omega_dvd : ω ^ (ω : Ordinal.{0}) ∣ α ↔ ∀ k, unit k ∣ α := by
  refine ⟨fun h k => dvd_trans (opow_dvd_opow _ (natCast_lt_omega0 k).le) h,fun h => ?_⟩
  apply dvd_of_mod_eq_zero
  by_contra he
  have hl := mod_lt α (opow_pos (ω : Ordinal.{0}) omega0_pos).ne'
  obtain ⟨β,hβ,hb⟩ := (lt_opow_of_isSuccLimit omega0_pos.ne' isSuccLimit_omega0).mp hl
  obtain ⟨k,rfl⟩ := lt_omega0.mp hβ
  have hm := h k
  unfold unit at hm
  rw [← div_add_mod α (ω ^ (ω : Ordinal.{0})),dvd_add_iff
    (dvd_mul_of_dvd_left (opow_dvd_opow _ (natCast_lt_omega0 k).le) _)] at hm
  exact hb.not_ge (Ordinal.le_of_dvd he hm)

def high : Points := ⟨highM,by
  refine ⟨⟨by decide,?_⟩,?_,by decide⟩
  · intro i hi hl
    change i < 2 at hl;interval_cases i;decide
  intro i hi
  change i < 2 at hi;interval_cases i <;> decide⟩

theorem above (hu : TRIO.seqlex Fan.summit.1 X.1.1) (k : Nat) :
    number high + unit k < number X := by
  have hs : standard (put high.1.1 k) :=
    ⟨(Powers.seed k).tree.data.1,(Powers.seed k).tree.data.2.1⟩
  rw [← put_number k high hs,number_lt]
  apply Peel.lex.mpr
  apply TRIO.seqlex_trans _ hu
  change TRIO.seqlex ((0,0,0)::(1,1,1)::(1,1,0)::_)
    [(0,0,0),(1,1,1),(2,1,0),(2,0,0)]
  exact .inr ⟨rfl,.inr ⟨rfl,.inl (by simp [TRIO.collt])⟩⟩

theorem split (hu : TRIO.seqlex Fan.summit.1 X.1.1) (he : number X = unit k * Order.succ α) :
    ∃ Y : Points, number Y = unit k * α ∧ rank highM < rank Y.1 ∧
      TransGen trio.Rel Y.1 X.1 ∧ X.1.1 = put Y.1.1 k := by
  have hlo : number high < unit k * α := by
    have ht := above hu k
    rw [he,Ordinal.mul_succ] at ht
    exact lt_of_not_ge fun h => ht.not_ge (_root_.add_le_add_left h _)
  have hh : Ord.eps (unit k * α) < rank X.1 := by
    rw [number_rank,he]
    exact Ord.eps_strictMono (mul_lt_mul_of_pos_left (Order.lt_succ α) (unit_pos _))
  obtain ⟨B,hb,_⟩ := Common.realizes X.1 hh.le
  have hl : Fixed.Large B.1 := (Epsilon.iff_large B).mp (by
    unfold Epsilon.Fixed;rw [hb,Ord.opow_eps])
  let Y : Points := ⟨B,hl⟩
  have hy : number Y = unit k * α := Ord.eps_strictMono.injective ((number_rank Y).symm.trans hb)
  have hr : rank highM < rank Y.1 := number_lt.mp (hlo.trans_eq hy.symm)
  refine ⟨Y,hy,hr,BMRank.rank_lt_iff.mp (hb.trans_lt hh),?_⟩
  have hs := put_standard hr.le (show unit k ∣ number Y from ⟨α,hy⟩)
  have hn : rank X.1 = rank (placed Y k hs).1 := by
    rw [number_rank,number_rank,put_number,hy,he,Ordinal.mul_succ]
  exact congrArg Subtype.val (Common.injective hn)

def Bare (P : Mat) := ∀ k Q, P ≠ put Q k

theorem split_any (X : Points)
    (hd : ¬ ω ^ (ω : Ordinal.{0}) ∣ number X) :
    ∃ k α, number X = unit k * Order.succ α := by
  classical
  rw [omega_dvd] at hd
  push Not at hd
  let n := Nat.find hd
  have hn : ¬ unit n ∣ number X := Nat.find_spec hd
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 from by
    intro h;rw [h] at hn;simp [unit] at hn)
  have hh : unit k ∣ number X := by
    by_contra h
    have hle : n ≤ k := Nat.find_min' hd h
    omega
  obtain ⟨α,ha⟩ := hh
  have hα : ¬ Order.IsSuccPrelimit α := by
    intro h
    obtain ⟨d,hd⟩ := isSuccPrelimit_iff_omega0_dvd.mp h
    apply hn
    rw [hk,unit_succ,ha,hd,← mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨d,_,rfl⟩ := Order.not_isSuccPrelimit_iff_succ_eq.mp hα
  exact ⟨k,d,ha⟩

theorem bare_iff (hu : TRIO.seqlex Fan.summit.1 X.1.1) :
    Bare X.1.1 ↔ ω ^ (ω : Ordinal.{0}) ∣ number X := by
  constructor
  · intro h
    by_contra hd
    obtain ⟨k,d,he⟩ := split_any X hd
    obtain ⟨Y,_,_,_,hy⟩ := split hu he
    exact h k _ hy
  intro hd k Q hq
  have hh : rank highM < rank X.1 := by
    apply (number_lt (X := high) (Y := X)).mp
    exact le_self_add.trans_lt (above hu 0)
  obtain ⟨Y,hy⟩ := lower hh.le hq
  have he : X.1.1 = put Y.1.1 k := by rw [hy];exact hq
  have hn := omega_dvd.mp hd (k+1)
  rw [index_eq he] at hn
  exact not_dvd_add (Nat.lt_succ_self k) _ hn

theorem certified (ih : Earlier X.1) (hu : TRIO.seqlex Fan.summit.1 X.1.1)
    (hd : ¬ ω ^ (ω : Ordinal.{0}) ∣ number X) : Certified X.1.1 := by
  obtain ⟨k,d,he⟩ := split_any X hd
  obtain ⟨Y,hy,hh,hr,he'⟩ := split hu he
  rw [he']
  apply put_certified (X := Y) (ih Y.1 hr) _ ⟨d,hy⟩ (he' ▸ X.1.2)
  exact (zero_le.trans_lt ((number_lt (X := high) (Y := Y)).mpr hh)).ne'


def RemainingCase (A : trio.State) := Critical A ∧ Bare A.1

theorem remaining_iff : RemainingCase A ↔ TRIO.seqlex Fan.summit.1 A.1 ∧
    ∃ d : Ordinal.{0}, d ≠ 0 ∧ rank A = Ord.eps (ω ^ (ω : Ordinal.{0}) * d) := by
  constructor
  · rintro ⟨hc,hb⟩
    let X := point hc.1
    obtain ⟨d,hd⟩ := (bare_iff (X := X) hc.2).mp hb
    have hn := (number_limit hc.1).ne_zero
    refine ⟨hc.2,d,fun hz => hn ?_,(number_rank X).trans (congrArg _ hd)⟩
    rw [hz,mul_zero] at hd;exact hd
  rintro ⟨hu,d,hn,he⟩
  have hd : ω ^ (ω : Ordinal.{0}) ∣ ω ^ (ω : Ordinal.{0}) * d := dvd_mul_right _ _
  have hc : Critical A := by
    apply critical_iff.mpr
    have hω := omega_dvd.mp hd 1
    simp only [unit,Nat.cast_one,opow_one] at hω
    exact ⟨hu,_,limit_iff.mpr ⟨mul_ne_zero (opow_pos _ omega0_pos).ne' hn,hω⟩,he⟩
  refine ⟨hc,(bare_iff (X := point hc.1) hu).mpr ?_⟩
  rw [Ord.eps_strictMono.injective ((number_rank (point hc.1)).symm.trans he)]
  exact hd

theorem all (H : ∀ A, Earlier A → RemainingCase A → Certified A.1) :
    ∀ A : trio.State, Certified A.1 := by
  apply all_of_critical
  intro A ih hc
  by_cases hb : Bare A.1
  · exact H A ih ⟨hc,hb⟩
  exact certified (X := point hc.1) ih hc.2 (fun hd => hb ((bare_iff (X := point hc.1) hc.2).mpr hd))

theorem rank_iff : Complete ↔ ∀ A, Earlier A → RemainingCase A → Correct A := by
  refine ⟨fun h A _ _ => BMRank.complete_iff.mp h A,fun h => ?_⟩
  apply Forest.complete
  apply all
  intro A ih hc
  obtain ⟨ho,he⟩ := h A ih hc
  apply BMRank.certified_of_rank ih hc.1.1.atomic
  · rw [← atomic_root hc.1.1.atomic A.2.1 A.2.2];exact ho
  rw [← BMRank.principal,← atomic_root hc.1.1.atomic A.2.1 A.2.2]
  exact he

theorem bounds_iff : Complete ↔ ∀ A, Earlier A → RemainingCase A → Remaining.At A.1 := by
  refine ⟨fun h A ih hc => Weak.bounds_iff.mp h A ih hc.1,fun h => ?_⟩
  apply Forest.complete
  apply all
  intro A ih hc
  have hb := h A ih hc
  apply certify ih hc.1.1.atomic _ hb
  rw [← atomic_root hc.1.1.atomic A.2.1 A.2.2]
  exact hb.1

#print axioms bare_iff
#print axioms certified
#print axioms remaining_iff
#print axioms rank_iff
#print axioms bounds_iff
end Finite
end Ytosk.Inverse.Weak
